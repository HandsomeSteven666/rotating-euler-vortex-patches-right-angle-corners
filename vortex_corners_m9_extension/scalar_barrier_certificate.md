# Exact certificates for three scalar barrier pairs

Date: 2026-12-08.

This note certifies exactly the two scalar inequalities in Huang–Tong–Zheng,
*Uniformly Rotating Vortex Patches with 90-Degree Corners*,
[arXiv:2608.13134v2](https://arxiv.org/html/2608.13134v2), equation (3.12), for
three rational parameter pairs. It also verifies the auxiliary bound
\(2\mu M<3/2\). It does **not** by itself prove that a fixed point is
continuous or that any new cornered vortex patch exists. Such a conclusion
requires a separate regularity argument replacing the original restriction
\(2\mu M<\log 2\).

## Proposition

Let

\[
\mu=\frac1m,
\qquad
A_{\mu,M}(s)=2\log\frac{\cosh(Ms/2)}{\sinh(M(1-s)/2)}
+M-M\frac{1-e^{-2\mu M}}{2\mu M}\bigl(1+\tanh(Ms/2)\bigr),
\]

\[
\zeta_0(M;2\mu M)
=-2\log\frac{1-e^{-M}}2-\frac{1-e^{-2\mu M}}{2\mu},
\qquad
I(\mu,M)=\int_0^1e^{-2\mu Ms}A_{\mu,M}(s)\,ds.
\]

For each of

\[
(m,M)\in\left\{\left(9,\frac{51}{10}\right),
\left(10,\frac92\right),\left(11,\frac{21}{5}\right)\right\},
\]

one has

\[
\zeta_0(M;2\mu M)<0,
\qquad I(\mu,M)<0,
\qquad 2\mu M<\frac32.
\]

The following rational-decimal intervals enclose the exact values. Their
endpoints are rounded outward from the rational intervals in the JSON file.

| \(m\) | \(M\) | \(2\mu M\) | Enclosure for \(\zeta_0\) | Enclosure for \(I\) |
|---:|---:|---:|---:|---:|
| 9 | \(51/10\) | \(17/15\) | \([-1.652662601738,-1.652662601737]\) | \([-0.007437118476,-0.006450726712]\) |
| 10 | \(9/2\) | \(9/10\) | \([-1.558515015641,-1.558515015640]\) | \([-0.012248188242,-0.010836488034]\) |
| 11 | \(21/5\) | \(42/55\) | \([-1.520658338844,-1.520658338843]\) | \([-0.017218537815,-0.015485022523]\) |

## 1. Removing the logarithmic endpoint singularity

Set

\[
b=2\mu,\quad c=bM,\quad q=e^{-c},\quad E=e^{-M},
\quad L=\log 2,\quad \eta=\frac{1-q}{c}.
\]

Integration by parts, as in the source's equation (3.9), gives

\[
I=2qH+\left[M-M\eta-qC\right]\eta,
\qquad C=2\log\cosh(M/2)=M-2L+2\log(1+E),
\]

where

\[
H=\frac1M\int_0^M
\left[e^{-bt}\log\cosh(t/2)-e^{bt}\log\sinh(t/2)\right]dt.
\]

Using

\[
\log\cosh(t/2)=\frac t2-L+\log(1+e^{-t}),
\]

\[
\log\sinh(t/2)=\frac t2-L+\log(1-e^{-t}),
\]

and integrating the logarithmic series term by term yields the exact identity

\[
H=-\frac{c\cosh c-\sinh c}{b^2M}
+\frac{2L}{c}(\cosh c-1)+\frac1M\sum_{k=1}^{\infty}d_k,
\]

\[
d_k=\frac{(-1)^{k-1}(1-E^kq)}{k(k+b)}
+\frac{1-E^k/q}{k(k-b)}.
\]

Termwise integration is legitimate: for \(0<b<1\), the sum of absolute
integrals of the individual logarithmic-series terms is bounded by
\(\sum_{k\ge1}(1/(k(k+b))+1/(k(k-b)))<\infty\).

## 2. An explicit tail bound

Every \(d_k\) is positive. For odd \(k\), both terms are positive. For even
\(k\), use

\[
d_k=\frac1k\int_0^M
\left(e^{-(k-b)t}-e^{-(k+b)t}\right)dt>0.
\]

For \(k\ge2\), in either parity,

\[
0<d_k\le\frac2{k(k-b)}<\frac2{k(k-1)}.
\]

Consequently, if \(S_N=\sum_{k=1}^Nd_k\),

\[
S_N<\sum_{k=1}^{\infty}d_k<S_N+\frac2N.
\]

The computation uses \(N=256\), hence the infinite sum is enclosed by
\([S_N,S_N+1/128]\). This deliberately coarse tail bound is already sufficient
to certify all three negative signs. No numerical quadrature is used.

## 3. Rational enclosures for elementary functions

All inputs are rational. The script uses Python's `fractions.Fraction` and
outward rounding to the rational grid \(10^{-60}\mathbb Z\). It uses no
third-party packages or floating-point arithmetic in the certificate.

### Exponentials

For \(x\ge0\), Taylor's theorem gives

\[
\sum_{k=0}^{159}\frac{(-x)^k}{k!}
\le e^{-x}\le
\sum_{k=0}^{160}\frac{(-x)^k}{k!}.
\]

The inequalities follow from the sign of the Taylor remainder; they do not
require the first terms to decrease in magnitude. These bounds are applied
to \(x=M\) and \(x=c\), with exact rational coefficients. The resulting
lower bounds are explicitly checked to be positive.

### The constant \(L\)

Use

\[
L=2\sum_{j=0}^{79}\frac{(1/3)^{2j+1}}{2j+1}+R,
\qquad
0<R\le\frac{2(1/3)^{161}}{161(1-1/9)}.
\]

### Small logarithms

For \(0\le x<1\),

\[
\sum_{k=1}^{40}\frac{(-1)^{k-1}x^k}{k}
\le\log(1+x)
\le\sum_{k=1}^{40}\frac{(-1)^{k-1}x^k}{k}+\frac{x^{41}}{41},
\]

\[
\sum_{k=1}^{40}\frac{x^k}{k}
\le-\log(1-x)
\le\sum_{k=1}^{40}\frac{x^k}{k}+\frac{x^{41}}{41(1-x)}.
\]

Monotonicity permits evaluation of these expressions at the rational lower
and upper endpoints enclosing \(E\). Finally,

\[
\zeta_0=2L+2[-\log(1-E)]-\frac{1-q}{b},
\qquad
\cosh c=\frac{q^{-1}+q}{2},\quad
\sinh c=\frac{q^{-1}-q}{2}.
\]

Thus every operation in the two final expressions uses only rational
arithmetic and proven interval bounds. The upper endpoints are strictly
negative, proving the proposition.

## 4. Reproduction and limits

Run:

```bash
python certify_scalar_barriers.py
```

The program writes `scalar_barrier_certificate.json`, including the exact
rational endpoints, and asserts all nine inequalities. The script was run
successfully on 2026-12-08. Ordinary high-precision quadrature was used only
as an exploratory cross-check before building the certificate; it is not
imported by or needed for the exact verification.

For comparison, the approximate integral values are

\[
-0.00694371258386,\quad
-0.01154206800737,\quad
-0.01635147902952.
\]

The source's Remark 3.1 already suggests numerical admissibility for these
symmetry orders. This note's incremental contribution is an explicit,
reproducible rational certificate for selected parameters. It does not
claim originality of the numerical observation or a solution of the
remaining free-boundary regularity problem.
