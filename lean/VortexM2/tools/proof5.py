"""Incremental one-worker Lean run with a cap on the new Windows child only."""
import argparse,ctypes,os,sys,time
import serial_check
import psutil

class Limit:
    NoSuchProcess=psutil.NoSuchProcess
    virtual_memory=staticmethod(psutil.virtual_memory)
    def __init__(self,args):
        self.args=args

    def Popen(self,*cmd,**kwargs):
        a=self.args
        limit=a.working_set
        if os.name=="nt":
            while True:
                available=psutil.virtual_memory().available//(1<<20)
                limit=min(a.working_set,available-a.reserve-230)
                if limit>=800: break
                time.sleep(3)
            print("Lean working set cap",limit,"MiB",flush=True)
        p=psutil.Popen(*cmd,**kwargs)
        if os.name=="nt":
            try:
                set_ws=ctypes.WinDLL("kernel32",use_last_error=True).SetProcessWorkingSetSizeEx
                set_ws.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_size_t,ctypes.c_uint32]
                set_ws.restype=ctypes.c_int
                # Allow trimming below the minimum. Enforce the maximum.
                if not set_ws(int(p._handle),204800,limit<<20,0x02|0x04):
                    raise ctypes.WinError(ctypes.get_last_error())
            except BaseException:
                if p.poll() is None:p.kill()
                p.wait()
                raise
        return p

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules",nargs="+")
    parser.add_argument("--label",default="proof5")
    parser.add_argument("--memory",type=int,default=2000)
    parser.add_argument("--reserve",type=int,default=3600)
    parser.add_argument("--timeout",type=int,default=150)
    parser.add_argument("--working-set",type=int,default=1152)
    parser.set_defaults(allow_warnings=False,from_source=False,missing=False)
    args=parser.parse_args()
    if args.working_set<800:parser.error("Working set is too small for this driver")
    serial_check.psutil=Limit(args)
    sys.exit(serial_check.run(args))
