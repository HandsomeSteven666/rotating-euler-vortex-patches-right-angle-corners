# Right-Angle Corners in Uniformly Rotating Euler Vortex Patches for Every Symmetry Order m ≥ 2

**任意旋转对称阶数（m ≥ 2）下带直角尖点的匀速旋转 Euler 涡斑的存在性**

**Xiuzhi Yang**

日期：2026-12-09。本文包括完整解析论证、已实际通过的计算证书接合、全部重数的覆盖，以及外部文献与 GitHub 材料的使用状态。

## 总定理

对每个整数

\[
m\ge2,
\]

存在有界、单连通且关于原点星形的平面区域，以及常数角速度，使

\[
D_t=R_{\Omega t}D,\qquad t\in\mathbb R,
\qquad\omega(x,t)=\mathbf1_{D_t}(x),
\qquad0<\Omega<\frac12,
\]

成为二维不可压 Euler 方程的旋转涡斑解。边界恰有 \(m\) 个角点，每个内角均为直角；角点以外是连续可微弧，旋转对称群恰为

\[
\operatorname{Rot}(D)
=\{R_{2\pi k/m}:k=0,1,\ldots,m-1\}.
\]

将最大半径归一为一后，角点正好位于这些旋转作用于单位横轴端点的位置。本文的全局量词覆盖所有整数重数。局部 Newton 球内的唯一性是相应求根论证的附带结论；本文不据此主张所有旋转涡斑的全局唯一性、稳定性或与某条指定分岔分支的同一性。

单位涡量和最大半径只是归一化。Biot–Savart 核的齐次性给出

\[
u_{\lambda D}(x)=\lambda u_D(x/\lambda),\qquad \lambda>0.
\]

因此可任意放大或缩小区域，保持同一角速度；将涡量乘以任意正数时，角速度乘以同一正数。角点数、直角及精确旋转对称群均保持不变。

**证明身份。** 二至十一重部分是本次内部形成并核验的解析与计算机辅助证明；十二重以上引用 Huang–Tong–Zheng 的预印本定理。这里没有声称获得外部同行评议，也没有声称全部解析论证已经在 Lean 等证明助手中形式化。严格数值部分使用精确有理输入、向外舍入区间、完整连续覆盖和明确的解析余项。

## 已完成的范围与最终标量判据

| 重数范围 | 存在性机制 | 完成依据 |
|---|---|---|
| 二重 | 两中心连续 Newton 定理 | 精确移心、完整残差、完整连续算子、收缩与自映射 |
| 三、四重 | 同中心连续 Newton 定理 | 完整残差、完整连续算子、收缩与自映射 |
| 五至八重 | 接触带 Schauder 定理 | 所有允许源图的严格接触符号、有限区间与解析角点尾的重叠 |
| 九至十一重 | 高度保持性与矩形补偿 | 精确有理标量判据、非退化及角点正则性 |
| 十二重以上 | 外部存在性定理 | arXiv:2608.13134v2，定理 1.1 与注 1.2 |

低重数最终使用以下量。表内上界均从证书的精确 dyadic 上端向上舍入；半径本身在证书中按精确有理数解释。

\[
Y_c=\|\mathcal F(c)\|,\qquad
\Gamma\ge\|\mathcal A\|,\qquad
q<1,\qquad\rho_{\mathrm{image}}<r.
\]

二重的残差列对应新中心，预条件子对应旧中心，二者由下文的移心定理连接；三、四重采用同中心：

\[
c=h\quad(m=2),\qquad c=0\quad(m\in\{3,4\}).
\]

| 重数 | 残差上界 | 连续预条件子范数上界 | 半径 | 收缩上界 | 映像半径上界 |
|---:|---:|---:|---:|---:|---:|
| 2 | `1.9130371823e-13` | `9.4718535739e2` | `1/200000000` | `9.4786307065e-1` | `4.7503656871e-9` |
| 3 | `1.8689433754e-10` | `5.2454490673e1` | `1/10000000` | `8.2896162351e-1` | `8.9648681535e-8` |
| 4 | `1.5354345334e-10` | `3.6300980872e1` | `1/10000000` | `7.2967587508e-1` | `7.7545997736e-8` |

这些标量来自已经完成的连续证书，而非仅从有限维矩阵或采样点推测。相应实际证据规模如下。

| 重数 | 连续残差段数 | 连续算子子区间数 | 整例展开依赖数 |
|---:|---:|---:|---:|
| 2 | 35 | 29091 | 32025 |
| 3 | 27 | 4028 | 6063 |
| 4 | 24 | 5960 | 8010 |

残差观察节点总数依次为 2216、1388、1376。每个有限连续覆盖均接上包含任意接近角点位置的解析尾部。总核验文件 `lowm_remaining/global_closure_certificate.json` 要求全部十个内部重数逐一完成后才允许生成全局结论。

## 精确解与固定候选轮廓的距离

设对应中心图为 \(G_c\)，精确解为 \(G\)。已经完成的 Newton 球给出

\[
\sup_{d>0}\frac{|G(d)-G_c(d)|}{d}\le r.
\]

两图高度均非负，而指数函数在这一区间上的导数绝对值至多为 \(1/m\)，因此

\[
\sup_\theta|f(\theta)-f_c(\theta)|
\le\frac{\pi r}{m},\qquad
d_H(\partial D,\partial D_c)\le\frac{\pi r}{m}.
\]

在最大半径归一为一的尺度下，保守上界为

| 重数 | 径向及边界 Hausdorff 距离上界 |
|---:|---:|
| 2 | `7.8539816340e-9` |
| 3 | `1.0471975512e-7` |
| 4 | `7.8539816340e-8` |

随附 `report/fixed_centers_m2_m3_m4.png`、SVG 和 PDF 为固定候选曲线的数值示意。上述距离约束针对由精确系数定义的数学中心曲线；绘图折线和像素误差另计。角点附近有缓慢的对数修正，全局尺度图片不解析极限切线，直角结论来自下文端点证明。

## 与真实解绑定的严格角速度区间

已有的严格中心积分与加权 Newton 球还给出如下角速度区间。表内端点都向外取整，并包含中心积分本身的区间误差；二重使用新残差中心。

| 重数 | 角速度区间下端 | 角速度区间上端 |
|---:|---:|---:|
| 2 | `0.159880056204125` | `0.159880065039875` |
| 3 | `0.301251721731123` | `0.301251839540877` |
| 4 | `0.353914749597039` | `0.353914837954361` |

这一传递有不依赖数值拟合的直接证明。对非负图及固定参数，

\[
b\ge0,\qquad
|A_b(G)-A_b(H)|\le\frac{9\pi}{16}
\left\|\frac{G-H}{s}\right\|_\infty.
\]

事实上，若取

\[
t=\cosh y,\qquad c=\cos s,
\]

则恒等式

\[
(t-c)^2-(1-c^2)(t^2-1)=(ct-1)^2\ge0
\]

在前半区间给出下列第一条核界，后半区间直接使用余弦非正：

\[
U(s,y)\le
\begin{cases}
1+\pi/(2s),&0<s\le\pi/2,\\
2,&\pi/2\le s\le\pi.
\end{cases}
\]

沿两个源图之间的竖直线段积分，使用非负高度处的密度不超过一，得到

\[
\frac1{2\pi}\left[
\int_0^{\pi/2}s\left(1+\frac\pi{2s}\right)ds
+\int_{\pi/2}^{\pi}2s\,ds\right]=\frac{9\pi}{16}.
\]

所以若中心积分球为

\[
A_b(G_c)\in[a_c-\varepsilon_A,a_c+\varepsilon_A],
\]

则真实根满足

\[
\left|\Omega-\left(\frac12-\frac{a_c}{m}\right)\right|
\le\frac{\varepsilon_A+9\pi r/16}{m}.
\]

完整来源及重复标量核验由 `physical_parameters_m2_m3_m4_certificate.json` 绑定。该文件只有在三例的真实存在性证书及独立整例审计全部通过后才生成。

角速度范围另有一个直接的解析检查。这里使用本问题的正参数，所构造图连续，且角点比例条件保证它在一段正长度区间内严格为正。设

\[
b=\frac2m>0,\qquad H=\max_{0\le s\le\pi}G(s).
\]

对正高度的精确角向积分为

\[
\int_0^\pi U(s,y)\,ds=2\pi,\qquad y>0.
\]

因为源柱包含在高度不超过最大值的矩形内，且积分核与密度非负，Tonelli 定理给出

\[
0<A_b(G)\le\int_0^H e^{-by}\,dy
=\frac{1-e^{-bH}}b<\frac1b.
\]

严格下界来自图在正测度集合上的正性。零高度边是二维零测集，不影响上述积分，也不要求正高度的角向恒等式在零高度继续成立。

代入本问题的参数和角速度恒等式，即得

\[
\frac12e^{-2H/m}\le\Omega<\frac12.
\]

因此严格正的角速度不依赖示意图或小数近似。上面的三个严格区间进一步给出了各构造解的定量位置。

## 第一部分：二至四重的完整解析证明

以下沿用解析稿的章节与公式编号，以便同原始证明文件和证书对应。

## 2. 从旋转 Euler 涡斑到成对积分方程

设涡量在涡斑内部为一，外部为零。取流函数和速度的约定为

\[
\psi_D(z)=\frac1{2\pi}\int_D\log|z-\zeta|\,d\zeta,
\qquad u=\nabla^\perp\psi_D,
\qquad \Delta\psi_D=\mathbf1_D.
\tag{2.1}
\]

固定整数与参数

\[
m\ge2,\qquad b=\frac2m.
\]

用角点起算的相位距离描述半周期。若连续函数满足

\[
G(0)=0,\qquad G(d)>0\quad(0<d\le\pi),
\]

定义径向函数及涡斑

\[
f(\theta)=\exp\left[-\frac1mG(m|\theta|)\right],
\quad |\theta|\le\frac\pi m,
\qquad f\left(\theta+\frac{2\pi}m\right)=f(\theta),
\tag{2.2}
\]

\[
D=\{\rho e^{i\theta}:0\le\rho<f(\theta)\}.
\]

记单位圆盘为 \(B\)，缺失区域为 \(B\setminus D\)。源点采用对数径向坐标，反射后只积分半周期。定义

\[
\begin{aligned}
N(s,y)&=\cosh y-\cos s,\\
U(s,y)&=1+\frac{\sinh y}{N(s,y)},\\
D_\pm(d,t;s,y)&=\cosh(t-y)-\cos(s\pm d),\\
W(d,t;s,y)&=2t+2\log N(s,y)-\log D_--\log D_+,\\
h_b(t)&=\frac{1-e^{-bt}}b,\\
K_b(d,t;s,y)&=W(d,t;s,y)-2h_b(t)U(s,y).
\end{aligned}
\tag{2.3}
\]

所有实积分中的对数均取正实数的自然对数；可积的孤立对数奇点按反常积分解释。定义

\[
\begin{aligned}
\Psi_G(d,t)&=\frac1{4\pi}\int_0^\pi\int_0^{G(s)}e^{-by}W(d,t;s,y)\,dy\,ds,\\
A(G)&=\frac1{2\pi}\int_0^\pi\int_0^{G(s)}e^{-by}U(s,y)\,dy\,ds,\\
H_b(d,t;G)&=\Psi_G(d,t)-A(G)h_b(t)
=\frac1{4\pi}\int_0^\pi\int_0^{G(s)}e^{-by}K_b(d,t;s,y)\,dy\,ds.
\end{aligned}
\tag{2.4}
\]

**引理 2.1：Euler 约化。** 若上述积分存在，且

\[
H_b(d,G(d);G)=0\qquad(0\le d\le\pi),
\tag{2.5}
\]

则边界上的修正流函数为常数，角速度为

\[
\Omega=\frac12-\frac{A(G)}m.
\tag{2.6}
\]

**证明。** 对目标点及第一个源扇区取

\[
z=e^{(-t+id)/m},\qquad
\zeta_k=e^{[-y+i(s+2\pi k)]/m}.
\]

根的乘积恒等式给出

\[
\sum_{k=0}^{m-1}\log|z-\zeta_k|
=\log|z^m-e^{-y+is}|.
\]

每个扇区的面积元为 \(m^{-2}e^{-by}\,dy\,ds\)。另外，

\[
\log\frac{|1-e^{-y+is}|}{|e^{-t+id}-e^{-y+is}|}
=\frac12\left[t+\log N(s,y)-\log D_-(d,t;s,y)\right].
\]

把负相位与正相位配对，得到

\[
\psi_{B\setminus D}(1)-\psi_{B\setminus D}(z)
=\frac1{m^2}\Psi_G(d,t).
\tag{2.7}
\]

单位圆盘内部满足

\[
\psi_B(z)-\psi_B(1)=\frac{|z|^2-1}{4}.
\]

因此修正流函数在目标边界点与角点取值相同，等价于

\[
\Psi_G(d,G(d))
=m^2(1-e^{-bG(d)})\left(\frac14-\frac\Omega2\right).
\]

代入式 (2.6)，右边正好为 \(A(G)h_b(G(d))\)，即式 (2.5)。此外，直接求目标高度导数可得

\[
\partial_t\Psi_G(0,0)=A(G).
\]

这解释了积分方程中角点处一阶项的抵消。若源图像满足有限线性锥界，\(U\) 的源面积积分在原点可积。证毕。

## 3. 精确的非解处导数与函数空间

下面的恒等式对任意允许的源图像成立，不要求它已经是方程的解。定义

\[
B_G(d,t)=\frac1{4\pi}\int_0^\pi e^{-bG(s)}W(d,t;s,G(s))\,ds,
\qquad B_G(d)=B_G(d,G(d)).
\tag{3.1}
\]

**引理 3.1：非解处恒等式。** 对固定源图像，

\[
H_t+bH=-B_G(d,t).
\tag{3.2}
\]

**证明。** 由式 (2.3) 逐项求导，

\[
W_t+W_y=2U.
\]

对源高度分部积分，并使用

\[
\int_{-\pi}^{\pi}\log(\cosh t-\cos\alpha)\,d\alpha
=2\pi(t-\log2),\qquad t\ge0,
\]

可知底边积分为零，故

\[
\Psi_t+b\Psi=A(G)-B_G(d,t).
\]

再由 \(h_b'+bh_b=1\) 得式 (3.2)。对数积分公式在正高度可由收敛的 Fourier 级数逐项积分得到，在零高度由对数可积性取极限。证毕。

选定精确候选函数 \(G_0\)，并设

\[
L(d)=1+\log\frac\pi d,
\qquad E=\{\phi\in C([0,\pi];\mathbb R):\phi(0)=0\},
\qquad \|\phi\|=\|\phi\|_\infty,
\tag{3.3}
\]

\[
G_\phi(d)=G_0(d)+d\phi(d),
\qquad \mathcal F(\phi)(d)=\frac{H_b(d,G_\phi(d);G_\phi)}{d^2L(d)}.
\tag{3.4}
\]

在角点取连续延拓 \(\mathcal F(\phi)(0)=0\)。这里的空间是 Banach 空间；其条件只固定角点的一阶锥形，不要求未知扰动可微或单调。

**引理 3.2：连续空间上的导数。** 假设基准图像有正下锥界、有限上锥界和高度界，且

\[
\lim_{d\downarrow0}\frac{G_0(d)}d=1.
\]

在下文指定的小球上，\(\mathcal F:E\to E\) 连续 Fréchet 可微，其导数为

\[
\begin{aligned}
(D\mathcal F(\phi)v)(d)
={}&-\frac{B_G(d)}{dL(d)}v(d)\\
&+\frac1{4\pi d^2L(d)}\int_0^\pi e^{-bG(s)}
K_b(d,G(d);s,G(s))s\,v(s)\,ds\\
&-bd\,\mathcal F(\phi)(d)v(d),
\qquad G=G_\phi.
\end{aligned}
\tag{3.5}
\]

**证明。** 对移动的源上边界使用微积分基本定理，对目标高度使用式 (3.2)，即得正观察距离处的导数。对数奇点附近先截去一个小邻域；截去部分由平移对数的可积估计控制，其余部分可用支配收敛。第 8 节的统一估计给出导数的算子范数连续性，进而由线段积分得到 Fréchet 可微性。

端点必须另作检查。对远源保留成对抵消，得到

\[
K_b=(d^2-t^2)U_y+2(t-h_b(t))U+R_3,
\qquad |R_3|\le C\frac{d^3}{s^3},\quad s\ge4d.
\tag{3.6}
\]

近源缩放后，源面积积分为 \(O(d^2)\)。远源的源面积积分被

\[
C|d^2-t^2|\log(1/d)+Cd^2
\]

控制。因 \(t/d\to1\)，除以 \(d^2L\) 后趋于零。源边界导数的绝对行积分同样为

\[
O(L^{-1})+O\left(\left|1-\frac{t^2}{d^2}\right|\right)=o(1).
\tag{3.7}
\]

另一方面，第 11 节的端点计算给出

\[
\frac{B_G(d)}{dL(d)}\longrightarrow\frac1{2\pi}.
\tag{3.8}
\]

因此式 (3.5) 的乘子项保持零端点值，源积分项的行质量趋于零，残差乘子项也趋于零。所有对象都在同一空间内。证毕。

将式 (3.5) 的前两项记作 \(\overline D_G\)。在基准点定义乘法算子与连续积分算子

\[
\mathsf D(d)=-\frac{B_{G_0}(d)}{dL(d)},
\qquad \overline D_{G_0}=\mathsf D(I+T).
\]

于是必须保留的精确分解是

\[
D\mathcal F(0)=\mathsf D(I+T)-M_{bd\mathcal F(0)}.
\tag{3.9}
\]

此处 \(M_v\) 表示乘以函数 \(v\)。忽略最后一项就等于把尚未求解的候选当作真解，后面的缺陷界不能这样计算。

## 4. 连续有限秩逆与带符号误差

### 4.1 观察坐标与真正的积分算子

候选轮廓采用

\[
\begin{aligned}
a(d)&=d\left(1-\frac d{2\pi}\right),\\
z(d)&=\left[1-\log\frac{2a(d)}\pi\right]^{-1},\\
G_0(d)&=a(d)[1-z(d)P(z(d))],\\
P(z)&=\sum_{n=0}^{N}c_nT_n(2z-1).
\end{aligned}
\tag{4.1}
\]

所有系数都是固定有理数。为使观察网格兼顾角点，使用同胚坐标

\[
r=\frac2\pi\arcsin\sqrt{z},\qquad 0\le r\le1.
\tag{4.2}
\]

这只改变自变量，不改变连续函数的上确界范数。积分算子的源变量亦变换到此区间。若仍写物理相位源变量，则其密度为

\[
(Tv)(d)=\int_0^\pi q(d,s)v(s)\,ds,
\qquad
q(d,s)=-\frac{e^{-bG_0(s)}K_b(d,G_0(d);s,G_0(s))s}
{4\pi d B_{G_0}(d)}.
\tag{4.3}
\]

变换源变量时必须包含精确 Jacobian。正距离处的行密度在 \(L^1\) 中连续，端点行范数由式 (3.7) 趋于零。因此该算子有界且把 \(E\) 映入自身。行密度的连续性还使单位球像一致连续，故该算子紧；以下逆公式实际上只需其有界性。

### 4.2 Woodbury 公式在函数空间上的意义

在精确节点上取值的算子记为 \(\Lambda\)，以非负分段仿射帽函数插值的算子记为 \(J\)。零端点不作为自由未知量。令

\[
P_N=J\Lambda,\qquad C=\Lambda TJ,\qquad Q=I+C,
\qquad S=I+P_NT.
\tag{4.4}
\]

**引理 4.1：连续有限秩逆。** 若有限矩阵 \(Q\) 可逆，则

\[
S^{-1}=I-JQ^{-1}\Lambda T
\tag{4.5}
\]

是 \(E\) 上的双侧逆。

**证明。** 在两个乘法次序中展开，并使用 \(\Lambda TJ=C\) 以及 \(Q=I+C\)，交叉项都化为零。由于取值和插值有界，式 (4.5) 定义有界算子。证毕。

数值逆只用来提出一个精确十进制矩阵 \(R\)。可逆性由真正的区间矩阵积分和 Neumann 检验给出：

\[
\varepsilon=\|I-RQ\|_\infty<1,
\qquad Q^{-1}=(I-(I-RQ))^{-1}R.
\tag{4.6}
\]

有限矩阵可逆并不单独给出所需的连续逆范数。为此，对节点行密度 \(q_i\) 构造源帽函数重建

\[
m_j=\int_0^1p_j(s)\,ds,
\qquad h_i(s)=\sum_j\frac{C^{\mathrm{mid}}_{ij}}{m_j}p_j(s),
\qquad \int_0^1|q_i(s)-h_i(s)|\,ds\le\delta_i.
\tag{4.7}
\]

质量、节点和重建系数都按精确数解释。先形成带符号的乘积 \(RC^{\mathrm{mid}}\)，再取绝对积分。由式 (4.5) 可得，例如，

\[
\|S^{-1}\|
\le1+V+\frac\varepsilon{1-\varepsilon}\|R\|_\infty R_q,
\tag{4.8}
\]

\[
V=\max_i\left[
\sum_k|(RC^{\mathrm{mid}})_{ik}|+
\sum_j|R_{ij}|\delta_j\right],
\qquad R_q=\max_j\int_0^1|q_j(s)|\,ds.
\]

这里重建误差针对整个连续源区间认证；它不是离散求和误差的猜测。

### 4.3 不丢失符号的投影缺陷

记

\[
\mathcal R=(I-P_N)T.
\]

假设已经对每一个连续观察点认证

\[
\int_0^1\left|q(r,s)-\sum_jp_j(r)q(r_j,s)\right|\,ds\le\tau(r).
\tag{4.9}
\]

定义真正的逆组合密度

\[
v_i(s)=\sum_j(Q^{-1})_{ij}q_j(s),
\qquad z_i=\int_0^1|v_i(s)|\tau(s)\,ds.
\]

**引理 4.2：带符号缺陷界。**

\[
\|S^{-1}\mathcal R\|
\le\sup_{0\le r\le1}
\left[\tau(r)+\sum_i p_i(r)z_i\right].
\tag{4.10}
\]

**证明。** 由式 (4.5)，对单位范数的任意连续函数，第一项 \(\mathcal R\) 的点值由 \(\tau\) 控制；第二项各分量为 \(v_i\) 与 \(\mathcal R\) 的积分，其绝对值不超过 \(z_i\)。插值帽函数非负，逐点相加即得结论。证毕。

实际认证时，用分段常数包络 \(w\ge\tau\)。将 \(R\) 与密度重建先带符号相乘，精确积分各源段上仿射函数绝对值乘以 \(w\)，再加入

\[
\|w\|_\infty\sum_j|R_{ij}|\delta_j
\]

及式 (4.6) 的 Neumann 余项。在观察帽函数断点和包络断点处分裂区间。每个观察子区间的最终上界可取该段包络加上两端组合量的最大值。这一处理利用了连续密度中的符号抵消，没有把有限维谱半径充当连续算子范数。

## 5. 连续积分证书如何覆盖奇点与观察区间

连续源积分包含直接对角和靠近半周期中心的反射对角。每个证书都先建立精确的强制分割：源端点、对角孔洞的两个端点、反射孔洞及其并集端点。可选的加密点仅在严格位于现有子区间内部时插入，删除可选点只会合并区间，不会漏掉一段。

在光滑源段上，区间形式 Taylor 系数包围整段上的导数。若段长为 \(h\)，第八阶 Taylor 系数界为 \(C_8\)，四点 Gauss 公式满足

\[
\left|\int_I f-Q_4(f)\right|\le\frac{h^9}{44100}C_8.
\tag{5.1}
\]

这里 Taylor 系数包含阶乘分母。绝对积分另行处理：四节点三次插值多项式用 Bernstein 系数包围，插值余项满足

\[
\int_I|f-p_3|\le\frac{h^5}{70}C_4.
\tag{5.2}
\]

故不会把带符号 Gauss 积分当成绝对积分。对源前缀和对角孔洞使用显式的对数积分上界；对观察参数则保留整个参数球，孔洞覆盖该球的全部移动对角。趋近角点的剩余无限区间由单独解析行界和乘子上下界覆盖。

提高效率时可以使用一个精确的分母沿界导数。令

\[
I(d)=4\pi B_{G_0}(d),\quad t=G_0(d),\quad v=G_0'(d),
\quad \rho(s)=e^{-bG_0(s)}.
\]

对源变量分部积分，源端点项相消，得到

\[
\begin{aligned}
I'(d)=\int_0^\pi\rho(s)\Bigg[
&2v+bG_0'(s)\log\frac{D_-}{D_+}\\
&-(v-G_0'(s))\frac{\sinh(t-G_0(s))}{D_-}\\
&-(v+G_0'(s))\frac{\sinh(t-G_0(s))}{D_+}
\Bigg]ds.
\end{aligned}
\tag{5.3}
\]

直接对角处的差系数与双曲正弦各消去一次距离；中心反射处使用 \(G_0'(\pi)=0\) 和局部二阶导数界。因此孔洞积分有有限的显式上界。若 \(B_n(d)=I(d)/d\)，则严格中点值和导数范围给出

\[
B_n(d)\in B_n(d_0)+\frac{d-d_0}{d}
\left(I'([d,d_0])-B_n(d_0)\right).
\tag{5.4}
\]

它保留了归一化中的相关性。单调候选还允许把孔洞绝对积分界乘以该孔左端的密度上界，进一步缩小包围。上述改动只改变严格估计的宽度，不改变积分对象。

所有接受的证书均要求有限的区间端点。无法形成有限包围时细分或拒绝该证书；不能把非数值端点经过最大、最小运算变成零。跨零整数次幂采用严格平方或乘法实现，另有单独修正版核证书保留全部有限性检查。最终依赖清单绑定每一张实际采用的子证书及其原始生产者。

## 6. 从连续迹残差到全域残差

本节只作用于固定光滑候选，不假设未知解单调。设

\[
H(d)=H_b(d,G_0(d);G_0).
\]

**引理 6.1：沿界迹恒等式。**

\[
H'(d)+bG_0'(d)H(d)=\mathcal C(d),
\tag{6.1}
\]

其中

\[
\mathcal C(d)=\frac1{4\pi}\int_0^\pi e^{-bG_0(s)}
\left[G_0'(s)\log\frac{D_+}{D_-}-G_0'(d)W(d,G_0(d);s,G_0(s))\right]ds.
\tag{6.2}
\]

**证明。** 对面积势的目标相位导数，把源相位导数转移到源上边界；反射配对后得到式 (6.2) 第一项。由式 (3.2)，目标高度导数给出另外两项。这也可在全周期上直接写成

\[
\mathcal C(d)=\frac1{4\pi}\int_0^{2\pi}e^{-bG_0(s)}
[G_0'(s)-G_0'(d)]
\left[G_0(d)+\log N(s,G_0(s))-
\log\bigl(\cosh(G_0(s)-G_0(d))-\cos(s-d)\bigr)\right]ds.
\tag{6.3}
\]

这里源图像按偶反射延拓。在移动对角处，导数差消去对数项的首阶系数，使严格求积比直接面积残差更稳定。证毕。

**引理 6.2：稳定的残差传递。** 假设固定候选满足 \(G_0'\ge0\)，且有完整连续界

\[
\left|\frac{\mathcal C(d)}{dL(d)}\right|\le E_*,
\quad 1\le L(d)\le L_*,
\qquad
\left|\frac{H(d)}{d^2L(d)}\right|\le Y_*,
\quad L(d)\ge L_*.
\tag{6.4}
\]

则

\[
\|\mathcal F(0)\|\le\max(Y_*,E_*).
\tag{6.5}
\]

**证明。** 令 \(x=\log d\)、\(F=H/(d^2L)\)。由式 (6.1)，

\[
F_x=\frac{\mathcal C}{dL}-
\left(2-\frac1L+bdG_0'(d)\right)F.
\tag{6.6}
\]

括号中的阻尼系数至少为一。从小距离端点向大距离积分，常数屏障 \(\max(Y_*,E_*)\) 保持不变。等价地，可用线性常微分方程的积分因子直接得到式 (6.5)。此传递方向稳定，不需要从中心反向积分到无限远的对数端点。证毕。

### 6.1 严格节点值与完整复椭圆余项

对每个精确有理端点的观察区间 \([a,b]\) 取 Chebyshev 节点

\[
L_j=\frac{a+b}{2}+\frac{b-a}{2}
\cos\frac{(2j+1)\pi}{2n},
\qquad d_j=\pi e^{1-L_j}.
\tag{6.7}
\]

每个输入球必须包含这个精确节点的更高精度包围。对角对数先精确提取，其系数的差商用完整多项式 Taylor 展开求值；剩余解析部分用带显式余项的求积。源前缀、对角截断和全部求积半径都加入节点误差。

由这些节点球作向外舍入的 DCT，得到插值多项式

\[
p_{n-1}(x)=\sum_{k=0}^{n-1}c_kT_k(x).
\]

若真实迹函数在参数为 \(\rho>1\) 的完整 Bernstein 椭圆内解析且有界于 \(M\)，则

\[
\|f-p_{n-1}\|_{[-1,1]}
\le\frac{4M\rho^{-n}}{1-\rho^{-1}}.
\tag{6.8}
\]

证明是把 Chebyshev 系数界 \(2M\rho^{-k}\) 与节点混叠关系合并，再求几何级数。节点区间误差已经保留在系数球中，不能用小节点残差直接替代式 (6.8)。有限多项式可用系数绝对和控制；也可在角变量均匀网格上求值，并加

\[
\frac\pi{2J}\sum_{k=1}^{n-1}k|c_k|
\tag{6.9}
\]

控制节点之间的变化。这是对有限多项式的严格改进，不改变解析余项。

### 6.2 复解析域不是从实节点推测的

候选式 (4.1) 在适当的截顶复透镜域内解析。对整个精确矩形覆盖，用完整复中心 Taylor 多项式认证

\[
|G_0'|\le K,
\qquad |\operatorname{Im}G_0'|\le c<1.
\tag{6.10}
\]

复解析无零证明分成中间区域与小距离区域两种。两者使用不同的几何前提。

**中间区域。** 此时所用透镜满足

\[
|\operatorname{Im}s|<\eta\min(\operatorname{Re}s,a_0,2\pi-\operatorname{Re}s),
\qquad \eta K<1.
\]

函数 \(G_0(s)\pm is\) 的虚部各留在长度为 \(2\pi\) 的开条带中。平均差商的虚部小于一，于是直接对角以外不会出现零点；条带条件排除所有非零周期零点。直接对角可精确分解为

\[
D=\frac{(s-d)^2}{2}(1+J^2)
\frac{\sinh Z_+}{Z_+}\frac{\sinh Z_-}{Z_-},
\quad J=\frac{G_0(s)-G_0(d)}{s-d},
\quad Z_\pm=\frac{G_0(s)-G_0(d)\pm i(s-d)}2.
\tag{6.11}
\]

因为 \(\operatorname{Re}(1+J^2)\ge1-c^2\)，各对数分支有一致选择。将源路径变形为从零到目标、再到完整周期终点的两段路径，式 (6.11) 给出可积的端点对数主项。完整源积分的上下对数界给出中间区域的粗解析上界。二重新中心在此处使用

\[
M=2\cdot10^6.
\]

**小距离与更深小距离区域。** 这两类透镜较宽，不要求前述乘积小于一。二重新中心的小距离证明使用

\[
\eta=2,\quad a_0=1/500,\quad K=2.5,\quad c=0.12,
\quad K_{\mathrm{loc}}=1.5,
\]

\[
\operatorname{Re}L\ge9,\qquad |\operatorname{Im}L|\le1.
\tag{6.12}
\]

更深小距离证明使用

\[
\eta=6,\quad a_0=10^{-4},\quad K=2,\quad c=0.06,
\quad K_{\mathrm{loc}}=1.3,
\]

\[
\operatorname{Re}L\ge13,\qquad |\operatorname{Im}L|\le1.2.
\tag{6.13}
\]

这里全局导数界与更强的局部导数界都按同一个精确候选认证。沿竖直段积分虚部导数界，结合实轴下锥界，可得

\[
\operatorname{Re}G_0(s)
\ge(0.4-c\eta)\min(\operatorname{Re}s,2\pi-\operatorname{Re}s)>0.
\tag{6.14}
\]

因此复密度模长不超过一。记 \(D_0=|d|\)，将源路径中距任一角点的实距离小于 \(20D_0\) 的部分归入近区。局部导数界保证这里的双曲正弦参数都落在模长小于 \(0.1\) 的圆盘内，因而

\[
\left|\log\frac{\sinh z}{z}\right|<0.01.
\]

直接对角使用式 (6.11) 的二次因子。反射角点则令 \(v=2\pi-s\)、\(Q=v/d\)，使用周期代表 \(-(v+d)\)，并保留精确商式

\[
\frac{G_0(v)-G_0(d)}{v+d}
=\frac{G_0(v)-G_0(d)}{v-d}\frac{Q-1}{Q+1}.
\tag{6.15}
\]

当 \(\operatorname{Re}Q>0\) 时，第二因子模长不超过一，虚部绝对值不超过 \(\tan(|\arg Q|/2)\)。两种小距离区域分别有

\[
1.5\tan(0.501)+0.12<0.96,
\qquad1.3\tan(0.601)+0.06<0.96.
\tag{6.16}
\]

故反射二次因子的实部也严格为正。这独立排除了近区的反射零点，不依赖中间区域的全局条带条件。显式对数积分将全部近区贡献控制在 \(1200D_0\) 以内。

远区令 \(\rho=\min(\operatorname{Re}s,2\pi-\operatorname{Re}s)\ge20D_0\)，沿完整目标同伦

\[
Z_\pm=G_0(s)-\tau G_0(d)\pm i(s-\tau d),\qquad0\le\tau\le1,
\tag{6.17}
\]

小距离版本的虚部偏差至多为 \(5D_0\)，更深版本至多为 \(4.3D_0\)。于是距离任一周期零点分别至少为 \(0.75\rho\) 和 \(0.785\rho\)。双曲正弦、双曲余切的下界和上界因此在整个同伦上有效。记式 (6.3) 中的单侧全周期核为

\[
\mathcal W(s,d)=G_0(d)+\log N(s,G_0(s))-\log D(s,d).
\]

用零目标处对数差为零的抵消，可得

\[
|\mathcal W(s,d)|\le16D_0(1+1/\rho).
\]

远区源积分不超过 \(51D_0\operatorname{Re}L\)。近区局部因子与远区同伦由正实目标连续接合，固定源参数下的可积一致主函数证明积分解析。再使用导数差上界，得到实际采用的两个归一化迹主界

\[
\frac4{4\pi}\left(\frac{1200}{9}+51\right)<60,
\qquad
\frac{3.3}{4\pi}\left(\frac{1200}{13}+51\right)<38.
\tag{6.18}
\]

四重和三重的小距离证明采用相同的近区因子与远区同伦结构，并使用各自已认证的更窄导数界。相应的观察椭圆必须整体落入实际认证的区域，包含实部和虚部范围；不是只检查节点或实轴。上述两套无零证明、对数相位界、解析积分界和精确矩形覆盖分别由对应解析引理与证书绑定。[A4]

## 7. 角点无限区间的 Mellin 残差模型

连续迹插值只覆盖有限的对数距离区间。剩下趋近角点的整个区间用另一个紧化模型处理。令

\[
\ell=L-\log2,\qquad w=\ell^{-1},\qquad
q(z)=1-zP(z),\quad p=q(w),
\quad z_v=\frac{w}{1-wv},\quad u=e^v,
\tag{7.1}
\]

\[
c(q)=\frac{2q}{1+q^2},
\qquad f_0(z)=\frac{P(z)^2}{1+q(z)^2}.
\]

定义欧氏补偿核及其纵向积分

\[
\begin{aligned}
K_E(1,p;u,y)
={}&2\log(u^2+y^2)
-\log((u-1)^2+(y-p)^2)\\
&-\log((u+1)^2+(y-p)^2)
-\frac{4py}{u^2+y^2},\\
F_p(u,q)&=\int_0^{uq}K_E(1,p;u,y)\,dy.
\end{aligned}
\tag{7.2}
\]

给定局部截止 \(\delta\) 与 Mellin 截止 \(R\)，令

\[
\begin{aligned}
J_R(w)&=\int_{-R}^R\left[
e^vF_p(e^v,q(z_v))-(1-p^2)c(q(z_v))\mathbf1_{v\ge0}
\right]dv,\\
B_\delta&=\int_\delta^\pi e^{-bG_0(s)}U(s,G_0(s))\,ds,\\
\ell_\delta&=1+\log\frac\pi{2\delta},\qquad z_\delta=\ell_\delta^{-1},\\
C_\delta&=B_\delta-\pi-\ell_\delta-\int_0^{z_\delta}f_0(z)\,dz.
\end{aligned}
\tag{7.3}
\]

**引理 7.1：紧化残差模型。** 在所述局部锥界和多项式界成立的端点区间，定义

\[
\mathcal M_m(w)=\frac{A(G_0)}m+
\frac{2P(w)-wP(w)^2+(1-p^2)
\left(C_\delta+\int_0^w f_0(z)\,dz\right)+J_R(w)}{4\pi}.
\tag{7.4}
\]

对宽参数版本有显式物理误差界

\[
\left|\frac{H(d)}{d^2}-\mathcal M_m(w)\right|
\le20\delta+20000d+200\frac d\delta+1000dL+
\frac{20e^{-R}}{4\pi}.
\tag{7.5}
\]

四重窄参数版本有更小的对应常数。

**证明。** 局部辅助图像取

\[
\widetilde G(s)=s\,q\left([1-\log(2s/\pi)]^{-1}\right).
\]

由两个对数倒数的差的精确恒等式，局部多项式界给出

\[
|G_0(s)-\widetilde G(s)|\le s^2,
\qquad |G_0(d)-dp|\le d^2.
\tag{7.6}
\]

把源区域分为近源、局部远源和外区。周期核与欧氏核的差由解析余项控制；近源缩放后对数面积积分有有限绝对上界。局部去密度、改图像以及目标高度替换分别给出式 (7.5) 中的多项式误差。对外区保留二阶项

\[
W-2tU=(d^2-t^2)U_y+O(d^3/s^3).
\tag{7.7}
\]

源上锥界使三阶余项面积积分为 \(O(d^3/\delta)\)。源高度分部积分给出

\[
\int_\delta^\pi\int_0^{G_0(s)}e^{-by}U_y\,dy\,ds
=B_\delta-\pi+\delta+
b\int_\delta^\pi\int_0^{G_0(s)}e^{-by}U\,dy\,ds.
\tag{7.8}
\]

式 (7.8) 的最后一项与补偿函数的二阶项相加，恰好留下与目标比例无关的 \(bA/2=A/m\)。这一步对奇数重数同样成立。

欧氏纵向积分的远端主项是

\[
F_p(u,q)=\frac{1-p^2}{u}c(q)+O(u^{-2}).
\]

关键的精确恒等式为

\[
c(q(z))=1-z^2f_0(z),\qquad \frac{ds}{s}=\frac{dz}{z^2}.
\]

因此局部二阶主项可精确积分为

\[
\int_d^\delta c(q(\widetilde z(s)))\frac{ds}{s}
=\ell-\ell_\delta-\int_0^{z_\delta}f_0+
\int_0^w f_0.
\tag{7.9}
\]

这消去了潜在的一阶对数发散修正，得到式 (7.4)。两条 Mellin 尾分别有指数衰减的显式界，合并为式 (7.5) 最后一项。所有误差在完整端点区间取上界，不依赖抽样观察点。证毕。

### 7.1 模型积分和观察变量也有严格余项

纵向积分可用 \(Z\log Z\) 原函数精确求出。唯一直接对角因子提取为

\[
uq(z_v)-p=v\mathcal D(w,v),
\]

\[
\mathcal D(w,v)=\operatorname{exprel}(v)q(z_v)
+\frac{w^2}{1-wv}\frac{q(z_v)-q(w)}{z_v-w}.
\tag{7.10}
\]

多项式差商使用完整 Taylor 系数计算，余下显式奇项是 \(-2(uq-p)\log|v|\)，可通过指数代换积分并认证截断尾。远区先代数消去二阶项，再用

\[
F_3(z)=\int_0^1\frac{t^2}{1+zt}\,dt
\]

写出稳定表达式；固定纵向 Gauss 公式另有整个参数椭圆上的误差界。紧变量的完整观察椭圆上，模型解析且可取

\[
|\mathcal M_{m,G}(w)|<10^6.
\]

这来自多项式复圆盘界、Möbius 像的圆盘包含、对角因子无零以及远区 \(F_3\) 分母无零，不能由实节点值推出。于是和第 6 节一样，对所有紧变量点同时加上 Chebyshev 插值余项、纵向求积余项和式 (7.5)。最后用

\[
\frac1L=\frac{w}{1+w\log2}
\tag{7.11}
\]

回到加权残差。

本构造实际认证的端点参数和界如下。二重行使用改进后的新中心，其他行使用各自原始固定中心。

| 情形 | 对数距离下界 | 局部截止 | Mellin 截止 | 观察节点数 | 完整端点残差上界 |
|---|---:|---:|---:|---:|---:|
| 四重 | 50 | \(e^{-23}\) | 20 | 96 | \(1.535434534\cdot10^{-10}\) |
| 三重 | 60 | \(e^{-30}\) | 25 | 112 | \(3.412714816\cdot10^{-12}\) |
| 二重新中心 | 65 | \(e^{-30}\) | 30 | 128 | \(9.290974217\cdot10^{-14}\) |

各行观察椭圆参数均为 \(3/2\)。这些是已完成的连续端点证书，并非整例存在性声明。[A5]

## 8. 显式的非线性导数连续模量

绝对收缩法在低重数时可能失败，但这不妨碍经过连续预条件后的 Newton 收缩。为此需要对整个连续扰动球给出导数模量。

**引理 8.1：三个定量模量。** 在式 (3.3) 的空间中，假设基准端点比例为一，并满足下表的锥界、高度界、参数界及基准导数范数界。则映射在半径 \(1/50\) 的开球上连续可微，且对

\[
0<r\le\frac1{100},\qquad \|\phi\|\le r,
\]

有

\[
\|D\mathcal F(\phi)-D\mathcal F(0)\|
\le C_*r(1-\log r).
\tag{8.1}
\]

| 适用版本 | 基准比例下界 | 基准比例上界 | 基准高度上界 | 参数上界 | 基准导数范数上界 | 常数 |
|---|---:|---:|---:|---:|---:|---:|
| 四重窄版 | \(2/5\) | \(13/10\) | \(8/5\) | \(1/2\) | 10 | 330 |
| 三重宽高度版 | \(2/5\) | \(13/10\) | \(16/5\) | 1 | 20 | 700 |
| 二重宽锥版 | \(2/5\) | 2 | \(16/5\) | 1 | 20 | 750 |

**证明。** 写周期对数为欧氏对数加光滑项：

\[
\log(\cosh v-\cos\alpha)
=\log\frac{v^2+\alpha^2}{2}+Q_0(v,\alpha).
\]

利用双曲余切的部分分式展开，可分别得到窄版 \(|\partial_vQ_0|<1\) 和宽版 \(|\partial_vQ_0|<2\)。因此任意允许的竖直位移满足

\[
|\Delta\log(\cosh v-\cos\alpha)|
\le2\log\left(1+\frac{|\Delta v|}{|\alpha|}\right)+2|\Delta v|,
\tag{8.2}
\]

宽版还满足

\[
U\le3+2/s,\qquad |U_y|<5/s^2.
\tag{8.3}
\]

源积分在 \(s=4d\) 处分开。近源使用 \(|\Delta t|\le rd\)、\(|\Delta y|\le rs\)，以及精确初等积分

\[
\int_0^A\log(1+a/v)\,dv
=A\log(1+a/A)+a\log(1+A/a).
\tag{8.4}
\]

直接对角与周期反射对角分别用此式处理。宽锥版给出

\[
\int_0^{\min(4d,\pi)}|\Delta W|\,ds
\le rd(86+88d)(1-\log r).
\tag{8.5}
\]

补偿变化满足

\[
2|\Delta h|U+2h_0|\Delta U|\le6rd+24rd/s.
\]

基准对数核的两个加权矩满足

\[
\int u|W_0|\,du<260,
\qquad \int u^2|W_0|\,du<700,
\qquad \int u^2|K_0|\,du<1180.
\tag{8.6}
\]

例如，控制对数时可取

\[
|W_0|\le26+4|\log u|+2\lambda(u-1)+2\lambda(2\pi/d-1-u),
\quad \lambda(v)=\max(-\log|v|,0),
\]

并逐项积分；密度变化使用 \(|\Delta e^{-bG}|\le brs\)。近源中乘子变化、源核变化、补偿变化和两项密度变化合计分别被下列常数控制：

\[
29+116+20+65+295=525.
\tag{8.7}
\]

远源必须保留式 (3.6) 的一阶抵消。目标路径上的角距离至少为 \(3s/4\)，对数的 Hessian 和三阶导数分别有 \(9/s^2\)、\(102/s^3\) 的界。由此得到

\[
\begin{aligned}
|\Delta W|&\le rd(6+48/s),\\
|W_0|&\le12d+20d/s,\\
|K_t|&\le42d/s^2+13bd+9bd/s,\\
|K_y|&\le552d^2/s^3+23bd^2/s^2,\\
|K_0|&\le d^2(45/s^2+12b+8b/s).
\end{aligned}
\tag{8.8}
\]

乘上正确的源权重并归一化后，五项贡献依次小于

\[
6+10+11+50+25=102.
\tag{8.9}
\]

因此宽锥版的边界算子满足

\[
\|\overline D_G-\overline D_{G_0}\|
<650r(1-\log r).
\tag{8.10}
\]

相同估计在窄版和宽高度版分别给出常数 300 和 600。窄版近、远贡献分别为 229、37；宽高度版分别为 510、68，均严格小于所取总常数。

还需处理式 (3.9) 中的残差乘子。沿扰动线段设

\[
f_\tau=\mathcal F(\tau\phi)-\mathcal F(0).
\]

精确导数公式给出

\[
\partial_\tau f_\tau=D\mathcal F(0)\phi
+(\overline D_{G_{\tau\phi}}-\overline D_{G_0})\phi
-bd\phi(d)f_\tau.
\tag{8.11}
\]

应用积分因子，若边界常数为 \(C_b\)，则

\[
\begin{aligned}
\|D\mathcal F(\phi)-D\mathcal F(0)\|
\le{}&(1+b\pi r e^{b\pi r})C_b r(1-\log r)\\
&+b\pi r e^{b\pi r}\|D\mathcal F(0)\|.
\end{aligned}
\tag{8.12}
\]

宽版使用 \(e^{b\pi r}<26/25\)，故常数分别不超过

\[
600(1+33/1000)+66<700,
\qquad650(1+33/1000)+66<750.
\]

窄版同理得到

\[
300(1+17/1000)+161/10<330.
\]

这证明式 (8.1)。全部估计是连续源变量上的绝对积分估计，不要求扰动可微，也不使用候选恰好满足方程。证毕。[A6]

从同一证明只取乘子贡献，还得到稍后需要的独立估计

\[
\sup_{d>0}\left|
\frac{B_{G_\phi}(d)-B_{G_0}(d)}{dL(d)}\right|
\le110r(1-\log r).
\tag{8.13}
\]

## 9. 同中心的连续 Banach 存在性定理

**定理 9.1。** 对同一个精确候选，假设已经在整个连续定义域上认证

\[
\|\mathcal F(0)\|\le Y,
\quad0<a_*\le\frac{B_{G_0}(d)}{dL(d)}\le a^*,
\quad\|S^{-1}\|\le s_*,
\tag{9.1}
\]

\[
\|S^{-1}(I-P_N)T\|\le Z_T,
\qquad\|\overline D_{G_0}\|\le\overline N.
\tag{9.2}
\]

令

\[
\mathcal A=S^{-1}\mathsf D^{-1},
\qquad\Gamma=s_*/a_*,\qquad\beta=b\pi,
\tag{9.3}
\]

\[
Z_0=Z_T+\Gamma\beta Y,
\qquad N_0=\overline N+\beta Y,
\qquad \Phi(r)=r^2\left(\frac34-\frac12\log r\right).
\tag{9.4}
\]

确认第 8 节相应模量假设后，若某个允许半径满足

\[
Z_0+\Gamma C_*r(1-\log r)<1,
\tag{9.5}
\]

\[
\Gamma Y+Z_0r+\Gamma C_*\Phi(r)<r,
\tag{9.6}
\]

则在闭球内存在唯一的零点。

**证明。** 乘子在闭区间上连续、处处为负且绝对值至少为 \(a_*\)，故其逆在同一空间上有界。式 (4.5) 给出另一双侧逆，因此 \(\mathcal A\) 有界并且可逆。由式 (3.9)，

\[
\|I-\mathcal A D\mathcal F(0)\|
\le Z_T+\Gamma\beta Y=Z_0.
\tag{9.7}
\]

Newton 映射

\[
\mathcal N(\phi)=\phi-\mathcal A\mathcal F(\phi)
\]

的导数范数由式 (9.5) 控制。沿径向线段积分第 8 节模量，并用

\[
\int_0^r s(1-\log s)\,ds=\Phi(r),
\]

得到式 (9.6) 的自映射界。闭球完备，Banach 定理给出唯一不动点；预条件子单射使该不动点必为原方程零点。唯一性仅限于该认证球。证毕。

实际组装时可用

\[
\overline N=a^*\left(1+\max_i\|q_i\|_1+\|\tau\|_\infty\right).
\tag{9.8}
\]

这里节点行范数控制插值算子，完整连续投影误差控制其余部分。这样，第 8 节所需的基准导数范数也有独立可核查来源。

## 10. 二重情形的移心定理

二重情形保留原候选构造的严格连续预条件子，同时使用一个残差更小的新候选。两个中心必须按各自精确系数区分，不能把一个中心的导数与另一个中心的残差直接混用。

设旧中心为 \(G_0\)，新中心为

\[
G_1(d)=G_0(d)+dh(d),
\qquad h\in E,
\qquad\|h\|\le\delta.
\tag{10.1}
\]

本构造通过精确 Bernstein 分段界认证了

\[
\delta=\frac1{625000000}.
\tag{10.2}
\]

先保留旧中心的 \(\mathsf D,T,S,\mathcal A\)，并假设新中心全域残差满足 \(\|\mathcal F(h)\|\le Y_1\)。

**引理 10.1：无循环的旧中心残差恢复。** 若宽锥版边界模量成立，则

\[
Y_0:=\|\mathcal F(0)\|
\le e^{\beta\delta}
\left[Y_1+\delta\overline N+650\Phi(\delta)\right].
\tag{10.3}
\]

**证明。** 沿 \(\tau h\) 使用精确方程

\[
\partial_\tau\mathcal F(\tau h)
=\overline D_{G_{\tau h}}h-bdh(d)\mathcal F(\tau h).
\]

从新中心向旧中心应用积分因子，指数损失至多为 \(e^{\beta\delta}\)。积分中的边界算子范数至多为

\[
\overline N+650\tau\delta[1-\log(\tau\delta)].
\]

积分即得式 (10.3)。这里使用的边界模量不假设完整导数范数，因此没有先假定旧残差小再证明它小的循环。证毕。

取得式 (10.3) 后，才检查

\[
N_0\le\overline N+\beta Y_0<20,
\]

从而可以使用常数 750 的完整导数模量。令

\[
\Sigma=\delta+r,
\qquad Z_0=Z_T+\Gamma\beta Y_0.
\]

**定理 10.2：移心连续求根。** 若

\[
Z_0+750\Gamma\Sigma(1-\log\Sigma)<1,
\tag{10.4}
\]

\[
\Gamma Y_1+Z_0r+750\Gamma[\Phi(\Sigma)-\Phi(\delta)]<r,
\tag{10.5}
\]

则以新中心为中心、半径为 \(r\) 的连续函数球内存在唯一零点。

**证明。** 在新中心坐标 \(\psi\) 中使用映射

\[
\psi\longmapsto\psi-\mathcal A\mathcal F(h+\psi).
\]

所有点距旧中心至多为 \(\Sigma\)，故式 (10.4) 控制导数。在从新中心出发的线段上，距旧中心至多为 \(\delta+t\)，积分模量恰为

\[
\int_0^r(\delta+t)[1-\log(\delta+t)]\,dt
=\Phi(\delta+r)-\Phi(\delta).
\]

这给出式 (10.5)。其余同定理 9.1。证毕。

例如，下面这组保守输入若全部由连续证书给出，便足以闭合二重情形：

\[
\Gamma\le1081,\quad Z_T\le0.854853,\quad
\overline N\le9,\quad a_*\ge0.02,
\quad Y_1\le2\cdot10^{-13},\quad r=5\cdot10^{-9}.
\]

严格标量运算给出

\[
Y_0<1.440021818\cdot10^{-8},\qquad
q<0.961044399,
\]

\[
\|\mathcal N(\psi)\|<4.827234153\cdot10^{-9}<r.
\tag{10.6}
\]

这是一组经过检查的充分条件；是否已有完整连续算子覆盖和新中心残差，仍由二重整例文件判定。[A7]

## 11. 从连续零点到恰好指定数目的直角尖点

**定理 11.1：几何闭合。** 假设已经得到连续图像零点，且

\[
G(0)=0,\quad0<G(d)\le\min(M,\kappa d),\quad
G(d)/d\longrightarrow1,
\tag{11.1}
\]

\[
H_b(d,G(d);G)=0,
\qquad B_G(d)>0\quad(0<d\le\pi).
\tag{11.2}
\]

则式 (2.2) 定义一个有界、星形、单连通的匀速旋转 Euler 涡斑；其边界恰有 \(m\) 个内角为直角的尖点，旋转对称群恰为 \(C_m\)，并有

\[
0<\Omega<\frac12.
\tag{11.3}
\]

**证明。** 有界紧支撑密度的二维对数势具有局部 Hölder 连续的一阶导数，任意指数小于一均可。可直接将速度积分分为目标附近和远区：近区的倒距离核可积，远区差商由二阶核控制，得到对数 Lipschitz 模量，因而得到上述 Hölder 性。正观察距离处的坐标变换光滑。由式 (3.2) 及式 (11.2)，隐函数定理给出

\[
G\in C^{1,\alpha}_{\mathrm{loc}}((0,\pi]),
\qquad G'(d)=\frac{H_d(d,G(d);G)}{B_G(d)}.
\tag{11.4}
\]

未知图像的可微性是结论，不能在应用隐函数定理前预设。成对核关于半周期中心反射对称，故

\[
H_d(\pi,t;G)=0,\qquad G'(\pi)=0.
\tag{11.5}
\]

接下来证明角点导数的极限。固定一个大于四的常数，将源区间分为与目标同尺度的近区、一个固定小截止以下的中间区及其外区。近区按目标距离缩放，边界对数由可积的对数函数控制，贡献为 \(O(d)\)；面积势梯度的倒距离奇点在二维可积，贡献同样为 \(O(d)\)。中间区保留成对展开，

\[
W(d,t;s,G(s))=2tU(s,G(s))+O(d^2/s^2),
\]

\[
\partial_dW(d,t;s,y)=2dU_y(s,y)+O(d^2/s^3).
\tag{11.6}
\]

写 \(q(s)=G(s)/s\)。由于 \(q(s)\to1\)，

\[
e^{-bG(s)}U(s,G(s))
=\frac1s\frac{2q(s)}{1+q(s)^2}+O(1)
=\frac{1+o(1)}s+O(1).
\tag{11.7}
\]

对面积梯度中的源高度积分再次分部积分，

\[
\int_0^{G(s)}e^{-by}U_y\,dy
=e^{-bG(s)}U(s,G(s))-1
+b\int_0^{G(s)}e^{-by}U\,dy.
\tag{11.8}
\]

最后一项在固定锥界下有一致上界，故同样只有式 (11.7) 的主对数项。由对数 Cesàro 估计，余下的 \(o(1)/s\) 积分是 \(o(\log(1/d))\)。外区贡献为 \(O(d)\)，因此

\[
\frac{B_G(d)}{dL(d)}\longrightarrow\frac1{2\pi},
\qquad
\frac{H_d(d,G(d);G)}{dL(d)}\longrightarrow\frac1{2\pi}.
\tag{11.9}
\]

式 (11.4) 随即给出

\[
G'(0^+)=1.
\tag{11.10}
\]

角点处的径向左右导数为

\[
f'(0^+)=-1,\qquad f'(0^-)=1.
\]

两条向内的边界射线切向量分别正比于

\[
(-1,1),\qquad(-1,-1),
\]

其内积为零，涡斑位于两者之间的向内扇区，内角就是 \(\pi/2\)。其余点由式 (11.4) 和式 (11.5) 正则。因此全部尖点恰为

\[
\left\{e^{2\pi ik/m}:0\le k<m\right\}.
\tag{11.11}
\]

任何旋转对称必须置换这一有限集合，因此旋转角只能是 \(2\pi/m\) 的整数倍；结合构造已有的周期性，对称群恰为所宣称的循环群。

式 (2.5) 给出边界上修正流函数为常数，故相对速度在正则边界弧上相切。边界现已分段连续可微，有限角点不贡献弧长通量，因此弱形式输运方程成立。由旋转坐标变换，得到匀速旋转的 Euler 涡斑。

最后，\(A(G)>0\) 给出 \(\Omega<1/2\)。速度在角点连续；相对速度的角点值同时属于两条不平行切线，故只能为零。在单位圆上的角点，角速度因此等于 Biot–Savart 速度的切向分量：

\[
\Omega=\frac1{2\pi}\int_D
\frac{1-y_1}{|e_1-y|^2}\,dy>0.
\tag{11.12}
\]

被积函数在圆盘内部为正，涡斑具有正面积，故严格不等式成立。证毕。[A8]

在同中心球上，式 (8.13) 证明式 (11.2) 的充分条件为

\[
110r(1-\log r)<a_*.
\tag{11.13}
\]

移心球则把 \(r\) 换成 \(\Sigma\)。正下锥界减去相应半径仍为正，保证图像正性；扰动属于 \(E\) 保证端点比例仍为一。因此从 Banach 零点到几何结论没有额外未验证的单调性假设。


## 第二部分：五重以上及全体整数的拼接

## 1. 同一个精确边界方程

使用从角点量起的距离坐标，以及成对的周期核：

\[
b=\frac2m,\qquad d\in[0,\pi],\qquad
N(s,y)=\cosh y-\cos s,
\]

\[
U(s,y)=1+\frac{\sinh y}{N(s,y)},\qquad
h_b(t)=\frac{1-e^{-bt}}b,
\]

\[
W(d,t;s,y)=2t+2\log N(s,y)
-\log\bigl(\cosh(t-y)-\cos(s-d)\bigr)
-\log\bigl(\cosh(t-y)-\cos(s+d)\bigr),
\]

\[
K_b=W-2h_b(t)U,\qquad
H_b(d,t;G)=\frac1{4\pi}\int_0^\pi\int_0^{G(s)}e^{-by}K_b(d,t;s,y)\,dy\,ds.
\]

要求解的方程是

\[
H_b(d,G(d);G)=0.
\tag{1}
\]

相应的势、角点导数及角速度为

\[
\Psi_b(d,t;G)=\frac1{4\pi}\int_0^\pi\int_0^{G(s)}e^{-by}W(d,t;s,y)\,dy\,ds,
\]

\[
A_b(G)=\frac1{2\pi}\int_0^\pi\int_0^{G(s)}e^{-by}U(s,y)\,dy\,ds,
\qquad \Omega=\frac12-\frac{A_b(G)}m.
\]

这些定义和低重数 Newton 方程完全一致。所有源高度依赖和角点补偿保留在同一个核中。

## 2. 从完整接触符号到真实解

### 引理 1：接触带存在性

设两条连续壁单调不减，并满足

\[
l(0)=u(0)=0,\qquad
0<cd\le l(d)<u(d)\le Cd\quad(0<d\le\pi).
\]

设存在严格位于两壁之间的连续单调图。考虑所有夹在两壁之间的单调图，允许首先在平方可积函数空间内取极限。若每个允许的源图都满足完整接触条件

\[
G(d)=l(d)\Longrightarrow H_b(d,l(d);G)>0,
\]

\[
G(d)=u(d)\Longrightarrow H_b(d,u(d);G)<0,
\tag{2}
\]

则方程 (1) 在这个接触带内有一个固定点。

**证明。** 令

\[
Q_b(t)=h_b(t)/t,\qquad F_b(d,t;G)=\Psi_b(d,t;G)/t.
\]

Huang–Tong–Zheng 的根映射由

\[
F_b(d,\mathscr R(G)(d);G)=A_b(G)Q_b(G(d))
\tag{3}
\]

定义。对固定输入，竖直根唯一，输出仍具有相应单调性。输入的统一有限高度界给出输出的一个统一有限高度界；这里不要求输出高度上界与输入高度上界相同。

由单调函数的 Helly 紧性及支配收敛，夹带在平方可积空间中紧、凸、非空。源区域的指示函数随图收敛而在一次可积范数下收敛。对数势核及角点导数核在有界矩形内可积，故势和角点系数连续。由严格单调根的夹逼，根映射在该紧凸集上连续。

定义截断映射

\[
\widehat{\mathscr R}(G)
=\min\{u,\max\{l,\mathscr R(G)\}\}.
\]

它连续地把紧凸集映入自身，Schauder 定理产生平方可积意义下的固定点。在当前递增距离坐标下，选取左连续单调代表：

\[
G(d)=\lim_{s\uparrow d}G(s)\quad(0<d\le\pi),\qquad G(0)=0.
\]

从几乎处处成立的截断等式中选取趋向任一内点的左侧序列。势对观察位置连续，竖直根唯一，原始壁连续，故截断等式延拓到该点。这个步骤仍允许图有跳跃，并没有提前使用待证的图连续性。如果下截断在某点活跃，固定点值必等于下壁，而 (2) 与竖直严格递减性推出根映射输出严格高于下壁，矛盾。上截断同理不可能活跃。因此截断完全消失，固定点满足 (1)。后面的正则性步骤再排除跳跃。

原始壁不单调时，可以先取其单调上下包络，再把包络接触传播到原始壁的极值位置。完整证明见 `lowm_analytic/contact_band_schauder_theorem.md`。本次五至八重的具体壁已有精确单调性证书。

### 引理 2：源图的无限维量词

固定观察位置、目标高度和补偿系数。记未归一化积分为

\[
J(v)=\int_0^\pi\int_0^{v(s)}e^{-by}K(s,y)\,dy\,ds,
\]

\[
N_- =\int_0^\pi\int_{l(s)}^{u(s)}e^{-by}[-K(s,y)]_+\,dy\,ds.
\]

则对每一个介于两壁之间的源图都有

\[
J(l)-N_-\le J(G)\le J(u)+N_-.
\tag{4}
\]

**证明。** 逐个源柱比较从下壁或上壁移动到实际图所增加、删去的积分。最不利的改变不超过整个条带中的核负部积分。对源位置积分即得 (4)。这个论证覆盖无限多个允许源图，不依赖只检查有限个候选图。

观察变量的有限区间采用两种严格办法。上部区间使用势商在角向及竖直方向的单调性形成混合端点测试。五重的中下部则先严格计算一个观察点的接触量，再用整个区间上的对数观察导数界控制变化。每一个证书由此断言整个闭区间的严格符号。

## 3. 五至八重的完整覆盖

具体壁由固定十进制有理系数的 Chebyshev 多项式定义。形状、宽度、角点线性修正均由配置文件固定；不同候选之间没有互换证书。几何验证把相关多项式转成有理 Bernstein 系数，并细分到各项符号严格确定。由此得到图的正性、单调性、宽度正性和端点锥条件。

五、六、七重的全部夹带满足

\[
\|u\|_\infty<\frac85,\qquad A_b(G)<\frac23,
\qquad b\|u\|_\infty<\log2.
\tag{5}
\]

八重的较强已认证界也满足 (5)。因此，接触带固定点得到后，HTZ 的局部非退化、跳跃排除与端点展开可以应用。常数高度帽不是再次引入的存在性假设。

以下数值只是原始严格界的保守简写。判断正性和端点重叠使用证书中的完整有理端点与向外舍入球。

| 重数 | 必要有限区间 | 有限验证下端的上界 | 已通过的严格正余量 |
|---:|---:|---:|---:|
| 5 | 100 个混合区间及 490 个导数区间 | `2.0401980e-9` | 混合部分大于 `4.27598e-6`；导数部分大于 `4.90241e-7` |
| 6 | 2453 个混合区间 | `1.9811839e-9` | 大于 `1.56889e-5` |
| 7 | 1857 个混合区间 | `1.9184526e-9` | 大于 `1.01825e-6` |
| 8 | 1318 个混合区间 | `2.0133169e-9` | 下壁大于 `3.94162e-4`；上壁大于 `8.17123e-5` |

各例的有限覆盖下端均严格小于

\[
e^{-20}=2.061153622438\ldots\times10^{-9}.
\]

解析角点尾部覆盖整个剩余开区间，包含任意接近角点的位置。精确相邻性与严格重叠证明

\[
(0,e^{-20}]\cup[d_*,\pi]=(0,\pi].
\tag{6}
\]

五重初始网格中还有 23 个更小的叶子，它们完全落在解析尾区内，不承担额外的覆盖义务。核验器从有限上端向下逐个验证真实完整证书，到达与解析尾部严格重叠的第一个端点后停止；它没有跳过中间任何缺失区间。

解析尾估计所用的周期核基础引理曾重新进行安全审计。最终采用的重算处理了全部 851968 个矩形，对可能跨过零的平方使用严格非负包围，并在所有最大、最小操作前检查有限性。得到

\[
M_{\mathrm{abs}}<5.512996<\frac{28}{5},\qquad
I_{\mathrm{near}}>-2.269803>-\frac{23}{10}.
\]

因此原解析常数仍然可用。替换关系由 `lowm_remaining/theory/safe_kernel_replacement_certificate.json` 显式绑定；已撤回的早期导数版本没有用于上述完成结论。

由引理 1、引理 2、完整覆盖 (6) 及正则性条件 (5)，得到五、六、七、八重真实旋转涡斑。端点展开给出一侧斜率为一；回到径向坐标后，各基本周期恰有一个内角为直角的角点。

## 4. 九至十一重：矩形补偿与角速度控制

这三例已有独立的完整稿件 `vortex_corners_m9_extension/manuscript_zh.md`，全部标量区间证书由 `verify_all.py` 实际重放通过。这里给出关键的新估计与逻辑连接。

在原半周期坐标中，令最大高度为

\[
H=g(0),\qquad b=2/m,\qquad
P_b(H)=\int_0^H ye^{-by}\,dy.
\]

当

\[
H>\log3,\qquad
L_H=\log\frac2{1-e^{-H}},
\]

定义

\[
C(H)=\frac{\pi^2}{24}
+\frac{L_H}{2}\log\frac{1+e^{-H}}{1-e^{-H}}.
\]

### 引理 3：矩形补偿

顶部势满足

\[
\Psi(0,H;g)\le P_b(H)+C(H).
\tag{7}
\]

**证明。** 本小节使用原全角周期上的未配对顶部核：

\[
W_H(\theta,y)=H+\log\frac{\cosh y+\cos\theta}
{\cosh(H-y)-\cos\theta}.
\]

它与第一节的半周期配对核采用相应的积分区域；这明确了角向配对产生的因子。将源区域补到整个高度矩形。核在整个角周期上的平均可精确积分，得到矩形积分恰为前一项。遗漏负部仅能增加实际区域相对于矩形的势，且负部角向支撑至多占半周期。核在最不利角位置满足

\[
W_H(\pi,y)=2\log\frac{e^y-1}{1+e^{y-H}}.
\]

其负部只出现在下部高度区间。去掉非负损失中的指数权重，并使用

\[
\int_0^{\log2}-\log(e^y-1)\,dy
=\int_0^1\frac{-\log u}{1+u}\,du
=\frac{\pi^2}{12},
\]

就得到 (7)。

令

\[
H_0=\frac{\log2}{b},\qquad
J_b(H)=\frac{h_b(H)}{2b}-P_b(H).
\]

如果一个固定点满足最大高度上界，并且

\[
H_0>\log3,\qquad M\ge H_0,
\qquad J_b(M)>C(H_0),
\tag{8}
\]

则

\[
A(g)<\frac m4.
\tag{9}
\]

事实上，反设不等式 (9) 失败。由全角积分可得

\[
A(g)\le h_b(H),
\]

因而最大高度至少达到临界高度。顶部固定方程与 (7) 推出

\[
J_b(H)\le C(H)\le C(H_0).
\]

但临界高度以上前一函数递减，最大高度不超过选定上界，因此 (8) 给出矛盾。若所选最大高度上界小于临界高度，(9) 直接由全角积分界得到。

实际使用的三组参数为

\[
(m,M)\in\left\{
\left(9,\frac{51}{10}\right),
\left(10,\frac92\right),
\left(11,\frac{21}{5}\right)
\right\}.
\]

有理区间认证同时验证高度保持性的两个标量条件与补偿条件 (8)。这些条件首先对各个固定参数给出 Schauder 固定点。由 (9) 得到竖直根的严格非退化；同一符号在潜在跳跃的整个反函数高度区间成立，从而排除跳跃。隐函数定理、中心核估计和角点展开再给出连续可微弧及端点斜率。各例满足

\[
\frac14<\Omega<\frac12.
\]

## 5. 十二重以上及总量词

Huang、Tong、Zheng 的 *Uniformly Rotating Vortex Patches with 90-Degree Corners*，arXiv:2608.13134v2，定理 1.1 证明所有十二重及以上的相应存在性。本次保留该外部依赖，不把原文的结论误写成所有低重数也已由原作者处理。

因此，本节完成的范围是

\[
m\in\{5,6,7,8,9,10,11\}\quad\text{and}\quad m\ge12.
\]

二、三、四重的完整连续 Newton 核验及其独立整例重放均已实际通过，因此整数集合的并集为

\[
\{2,3,4\}\cup\{5,6,7,8\}\cup\{9,10,11\}
\cup\{m\in\mathbb Z:m\ge12\}
=\{m\in\mathbb Z:m\ge2\}.
\]

这里的全称命题同时规定角点数恰好等于重数。一个高重数涡斑偶然也在较低阶旋转下保持不变，不会被计为另一个低重数存在性证明。


## 第三部分：文献、GitHub 手稿与 AI 成果的使用状态

主要外部存在性来源是 De Huang、Jiajun Tong、Xiaopeng Zheng 的 [Uniformly Rotating Vortex Patches with 90-Degree Corners](https://arxiv.org/html/2608.13134v2)，版本日期为 2026-08-27。该版本明示覆盖十二重以上，并给出相关固定点与正则性框架；本文的低重数证明不被归到原作者名下。

本次还核对了 GitHub 上的数学手稿、形式化文件和数值代码，保留内容标识与查询记录。没有把同名流体问题或有额外正则性假设的形式化命题当成本题的存在性定理。

| 材料 | 核对状态 | 在本证明中的地位 |
|---|---|---|
| [MColbrook/AIM 问题 1057 手稿](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/problems/1057-the-limiting-contact-geometry-of-corotating-vortex-patch-pairs.md) | 固定版本核对；状态为 PARTIAL | 讨论双涡斑分支的接触极限；没有提供本题单个连通涡斑的低重数闭合 |
| [Google DeepMind 的 RotatingVortexPatch.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/PlanarEuler/RotatingVortexPatch.lean) | 固定内容核对；本次未编译 | 命题以前提形式要求 \(C^{1,1}\) 可容许边界及正法向导数；没有被用作角点存在性黑箱 |
| [Sam-J-Harris/vortex_patch_and_sheet_equilibria](https://github.com/Sam-J-Harris/vortex_patch_and_sheet_equilibria) | 数值代码及说明核对 | 数值构造参考，不替代连续存在性证书 |
| OpenAI 与 Anthropic 的相关检索结果 | 查询范围和命中记录已保存 | 本次实际依赖链没有采用它们的新定理；没有因未同行评议而排除可用结果 |

查询记录在 `lowm_remaining/source_recheck_20261209.json` 与 `source_audit_continuation.md`。有限检索范围与发生过的查询超时均已记录，不据此宣称不存在其他尚未发现的工作。

## 第四部分：证书读取与复核

完整证据包保留精确候选系数、所有严格积分子区间、连续残差节点、完整区间余项、解析尾部、原生产程序、独立复核脚本与展开 SHA256 依赖。历史失败版本及优化实验不会因为保存在同一目录就自动进入证明链；有效依赖以最终整例证书及全局证书为准。

在解压后的根目录，已安装随附 `lowm_remaining/report/requirements_replay.txt` 所列版本后，执行

```bash
python lowm_remaining/verify_global_closure.py
```

可重放最终集合覆盖、各整例的文件身份、五至八重的完整接触覆盖及九至十一重的精确标量判据。进一步的独立连续残差重放与连续算子重放入口均在解析索引和各整例审计文件中列明。读取已有证书的核验不会被描述成重新计算了每一次自适应源积分。

最终全局证书的 SHA256 为

```text
5ceec97c104ca6d81c8602ef6f6960ef1c7d5d79e62023d20daf99ebfc2b74c4
```

本文构造的完整整数覆盖为

\[
\{2,3,4\}\cup\{5,6,7,8\}\cup\{9,10,11\}
\cup\{m\in\mathbb Z:m\ge12\}
=\{m\in\mathbb Z:m\ge2\}.
\]

角点数和精确旋转群均随每个对应整数一并得到，因此这里没有用一个高重数解的低阶旋转不变性来代替低重数构造。

## 13. 解析与证书索引

以下是本节各部分对应的完整推导和独立核验资料。最终整例文件的展开依赖清单记录实际采用的精确版本，不能用文件名相同但内容不同的开发版本替换。

- **[A1] 连续求根接口。** `theory/completed_newton_case_interface.md`、`theory/final_newton_assemblers_v4_independent_audit_v2.md`，及其独立标量与源身份核验文件。
- **[A2] 连续有限秩逆。** `newton/continuous_density_inverse_certificate.md`、`newton/localized_preconditioned_defect.md`、`theory/density_inverse_independent_audit.md`。连续密度重建、绝对积分和左 Neumann 修正均在这些文件中明确。
- **[A3] 连续观察覆盖。** `newton_tail/engine_v3/` 与 `newton_tail/engine_lowm_v4/` 的冻结证明和生产者；`theory/newton_production_versions_v4.md` 指明各重数实际选用的包络与端点前缀；`newton_tail/verify_portable_continuum_v2.py` 执行只读覆盖重放。
- **[A4] 连续迹残差。** `newton/continuous_trace_to_global_residual.md`、`newton/trace_point_certificate_notes.md`，以及 `theory/holomorphic_trace_middle.md`、`theory/holomorphic_trace_small_d.md` 和低重数、新中心的相应复解析扩展文件。各完整区间的节点、生产者和椭圆余项均入依赖清单。
- **[A5] Mellin 端点。** `theory/endpoint_mellin_residual_reduction.md`、`theory/endpoint_mellin_residual_m2_m3.md`、`theory/endpoint_mellin_residual_L50.md`、`theory/endpoint_mellin_recentered_L65.md`，及对应端点节点、全椭圆余项、全局常数和物理误差证书。
- **[A6] 非线性模量。** `theory/explicit_weighted_derivative_modulus.md`、`theory/uniform_nonlinear_modulus_m2_up.md`、`theory/wide_cone_nonlinear_modulus.md`。其精确标量检查器仅核验常数算术，积分算子估计由正文证明承担。
- **[A7] 移心接口。** `theory/recentered_newton_theorem.md`、`refine_m2_corrected/center_displacement_certificate.json`、`theory/center_displacement_independent_audit.json`，以及 `verify_recentered_m2_closure.py`。
- **[A8] 几何闭合。** `theory/newton_root_to_exact_corners.md`。实源周期项导数的独立补证见 `newton_tail/periodic_source_gradient_bound.md`，给出 \(|Q_v|\le |v|(1/2-2/\pi^2)\)，已加入最终依赖树。
- **[A9] 四重实际整例。** `case_m4_newton_closure.json` 与 `theory/completed_case_m4_independent_audit.json`。前者包含完整展开的依赖哈希，后者记录独立只读复核。

本节新增解析推导和计算辅助证书属于本次协作形成的数学手稿；其独立核查是本工作内的复核，不表示已经外部同行评议，也不表示已经转换为形式证明助理中的完全形式化证明。

## AI 使用声明

本文使用 ChatGPT 辅助推导，尚未经过同行评议。
