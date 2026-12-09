"""Rigorous Arb Darboux bounds for two compactified Euclidean kernels.

No vortex-patch existence claim is made. Endpoint holes are bounded
analytically; all remaining cells are enclosed by real ball arithmetic.
"""
from flint import arb,ctx
from fractions import Fraction as F
from pathlib import Path
import json,time,sys,hashlib

def aa(x):
    if isinstance(x,F):return arb(x.numerator)/x.denominator
    return arb(x)

def interval(a,b):return aa(a).union(aa(b))

def square(x):
    lo=x.lower();hi=x.upper()
    if lo>=0:return (lo*lo).union(hi*hi)
    if hi<=0:return (hi*hi).union(lo*lo)
    return arb(0).union(x.abs_upper()**2)

def numerator(u,q):
    lo=u.lower()**2*(1+q.lower()**2)
    hi=u.upper()**2*(1+q.upper()**2)
    return lo.union(hi)

def split(a,b,n):return [a+(b-a)*F(j,n) for j in range(n+1)]

def Kweighted(u,q):
    N=numerator(u,q)
    dm=square(u-1)+square(u*q-1)
    dp=square(u+1)+square(u*q-1)
    assert N>0 and dm>0 and dp>0
    return u*(2*N.log()-dm.log()-dp.log())-4*q/(1+q*q)

def Wlower(u,q,p):
    N=numerator(u,q)
    dm=square(u-1)+square(u*q-p)
    dp=square(u+1)+square(u*q-p)
    return (2*N.lower().log()-dm.upper().log()-dp.upper().log()).lower()

def Fseries(v,N=24):
    z=arb(0)
    for k in range(N-1,-1,-1):z=z*v+aa(F((-1)**k,k+3))
    rho=arb(2)/3
    err=rho**N/((N+3)*(1-rho))
    return z+arb(0,err.upper())

def Kcompact(v,q):
    am=(-2*q-2)/(1+q*q);ap=(-2*q+2)/(1+q*q);B=2/(1+q*q)
    cm=am+B*v;cp=ap+B*v
    vm=v*cm;vp=v*cp
    assert abs(vm)<arb(2)/3 and abs(vp)<arb(2)/3
    # Generic Arb power on an interval containing zero is nonfinite in the
    # installed binding. Repeated multiplication is an inclusion-preserving
    # polynomial evaluation, including when either c factor crosses zero.
    return (am+ap)*B+B*B*v-(cm*cm*cm)*Fseries(vm)-(cp*cp*cp)*Fseries(vp)

def main():
    ctx.prec=100
    nu=int(sys.argv[1]) if len(sys.argv)>1 else 1024
    nq=int(sys.argv[2]) if len(sys.argv)>2 else 96
    nv=max(128,nu//4)
    h=F(1,65536)
    q0=F(37,50);q1=F(63,50)
    qs=split(q0,q1,nq)
    qballs=[interval(a,b) for a,b in zip(qs[:-1],qs[1:])]
    us=split(h,1-h,nu//4)+split(1+h,F(4),3*nu//4)
    pairs=list(zip(us[:nu//4],us[1:nu//4+1]))
    start2=nu//4+1
    pairs+=list(zip(us[start2:-1],us[start2+1:]))
    moment=arb(0);nearB=arb(0)
    finite_near_moment=finite_near_boundary=finite_far=0
    far_zero_crossing_boxes=0
    start=time.perf_counter()
    for j,(lo,hi) in enumerate(pairs):
        u=interval(lo,hi)
        kup=arb(0);wlo=arb.pos_inf()
        for q in qballs:
            kval=Kweighted(u,q)
            assert kval.is_finite(), 'Nonfinite near moment box'
            finite_near_moment+=1
            kup=max(kup,kval.abs_upper())
            for p in [aa(q0),aa(q1)]:
                wval=Wlower(u,q,p)
                assert wval.is_finite(), 'Nonfinite near boundary box'
                finite_near_boundary+=1
                wlo=min(wlo,wval)
        moment+=aa(hi-lo)*kup
        nearB+=aa(hi-lo)*wlo
        if j%256==0:print('near',j,'of',len(pairs),'seconds',time.perf_counter()-start,flush=True)
    hh=aa(h)
    prefix=2*hh+hh**2*(1+arb(3).log()-2*hh.log())
    hole=2*hh*(1+hh)*(2*arb(3).log()+arb(10).log())+4*hh*(1+hh)*(1-hh.log())+4*hh
    moment+=prefix+hole
    ratio=(1+aa(q0)**2)/(1+aa(q1)**2)
    nearB+=2*hh*ratio.log()+4*(hh*hh.log()-(1+hh)*(1+hh).log())
    # The omitted |u-1|<h contribution to W is nonnegative.
    uh=interval(1-h,1+h)
    hole_lo=Wlower(uh,interval(q0,q1),aa(q0))
    hole_hi=Wlower(uh,interval(q0,q1),aa(q1))
    assert hole_lo.is_finite() and hole_hi.is_finite()
    assert hole_lo>0 and hole_hi>0
    vs=split(F(0),F(1,4),nv)
    far=arb(0)
    for j,(lo,hi) in enumerate(zip(vs[:-1],vs[1:])):
        v=interval(lo,hi);up=arb(0)
        for q in qballs:
            kval=Kcompact(v,q)
            assert kval.is_finite(), 'Nonfinite compactified far box'
            finite_far+=1
            cp=(-2*q+2+2*v)/(1+q*q)
            if cp.contains(0):far_zero_crossing_boxes+=1
            up=max(up,kval.abs_upper())
        far+=aa(hi-lo)*up
    moment+=far
    assert finite_near_moment==len(pairs)*nq
    assert finite_near_boundary==2*len(pairs)*nq
    assert finite_far==nv*nq
    assert moment.is_finite() and nearB.is_finite() and far.is_finite()
    out=dict(status='Rigorous Arb integral bounds with safe polynomial powers and every box finite',
        q_interval=['37/50','63/50'],p_interval_for_boundary=['37/50','63/50'],
        precision=ctx.prec,u_cells=len(pairs),q_cells=nq,v_cells=nv,
        absolute_moment_upper=str(moment.upper()),near_boundary_integral_lower=str(nearB.lower()),
        compactified_far_moment_upper=str(far.upper()),analytic_hole_bound=str(hole.upper()),
        seconds=time.perf_counter()-start,
        moment_below_six=bool(moment<6),near_boundary_above_minus_5_over_2=bool(nearB>arb('-2.5')),
        moment_below_5_6=bool(moment<arb('5.6')),
        near_boundary_above_minus_2_3=bool(nearB>arb('-2.3')),
        finite_near_moment_boxes=finite_near_moment,
        finite_near_boundary_boxes=finite_near_boundary,
        finite_far_boxes=finite_far,
        far_zero_crossing_boxes=far_zero_crossing_boxes,
        every_evaluated_box_finite=True,
        producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
    print(json.dumps(out,indent=2),flush=True)

if __name__=='__main__':main()
