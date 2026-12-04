# 单个光子球与任意多个严格偏折峰

入口是 [Relativity.lean](Relativity.lean) 中的 **Deflection.arbitrarily_many_deflection_peaks**。其类型 **ArbitrarilyManyPeaks** 在 [Deflection.lean](Deflection.lean) 定义，没有待调用者提供的假设。

对每个自然数 \(N\)，存在一个度规函数 \(f\)、一个简单视界 \(h\) 和一个外部非退化光子球 \(p_{\rm ph}\)。对发射、接收半径均为 \(10\) 的折返零光线，总方位角在冲量参数上有至少 \(N\) 个不同的严格局部极大值。构造依赖 \(N\)，允许更多峰。

## 定理的物理量

使用面积半径规范 \(ds^2=-f\,dt^2+f^{-1}dr^2+r^2d\Omega^2\)，定义
\[
U(r)=f(r)/r^2,\quad m(r)=r(1-f(r))/2,\quad b(R)=1/\sqrt{U(R)},\qquad
A_T(R)=\int_R^T\frac{2\,dr}{r^2\sqrt{U(R)-U(r)}}.
\]

* **Exterior** 同时要求 \(f\) 在正半径处光滑、视界内负而外正、\(f'(h)>0\)、\(f\to1\) 和质量函数趋于有限值。在 \(p_{\rm ph}\) 处有 \(U'=0,\ U''<0\)，其余外部的 \(U'\) 在两侧分别严格为正和负。
* 爱因斯坦方程在这一规范下给出 \(8\pi\rho=2m'/r^2,\ p_r=-\rho,\ 8\pi p_t=-m''/r\)。源码用等价径向不等式 \(r|m''|\le2m'\) 表达主导能量条件。几何对象按这一球对称约化表述，库中没有建立一般四维洛伦兹流形和曲率张量的坐标化理论。
* **ImpactPeak** 在 \(b(R)\) 的一个邻域内对所有允许的折返光线作严格比较。顶层结论还证明这些峰的 \(b(R_i)\) 两两不同，以及每一个 \(p_{\rm ph}<R<10\) 的核函数都可积。Lean 的全定义实数除法和积分在端点处取值的约定不会产生虚假的不可积样本。**null_branch** 验证归一化能量与角动量给出的径向速度满足零条件和方位角积分核。

## 证明中的严格性

1. [Profile.lean](Profile.lean) 对任何 \(N\) 构造严格递增的光滑函数，在指定的互异节点一、二阶导数均为零，在固定区间外精确等于恒等映射。[Background.lean](Background.lean) 确定原始度规族的视界、唯一光子球和应力界。
2. [Annulus.lean](Annulus.lean) 将上述变换缩放到 \(r=2\) 附近。把一、二阶径向导数写成缩放变量的连续函数后，紧性给出整个环带上的统一能量余量。再混入少量严格下降的背景势，得到满足所有外部条件的同一个度规。
3. [Samples.lean](Samples.lean) 用三阶泰勒余项估计和真实积分下界，使每个指定区间的中间光线同时高过两个端点。两端有一致的可积上界。所有区间互不相交。
4. [Observer.lean](Observer.lean) 用控制收敛证明 \(A_T(R)\) 对 \(R\) 连续。为排除平顶，先让观测半径 \(T\) 在 \(10\) 左侧的小开区间内变化，保持所有高低关系。对 \(x<y<t<u\) 有
   \[
   A_u(x)-A_t(x)<A_u(y)-A_t(y).
   \]
   两边都是从 \(t\) 到 \(u\) 的附加积分。\(U(y)<U(x)\) 使右边的积分核处处更大。因此，如果某个 \(T\) 有两个并列最大点，那么它们之间的开区间与其他观测半径的同类开区间互不相交。实数轴上这样的非空开区间至多可数。避开有限个取样区间对应的全部例外半径，可以选到同一个 \(T\)，使每个区间都有唯一的内部最大点。
5. [Rescale.lean](Rescale.lean) 取 \(c=T/10\)，将原度规换为 \(r\mapsto f(cr)\)。源码证明全部外部条件保持且 \(A^{\rm new}_{10}(R)=A^{\rm old}_{T}(cR)\)。冲量参数在折返区间严格递增，于是得到题设半径和参数下的严格峰。

## 复核

在本目录的 WSL 或 Linux shell 中运行：

~~~sh
bash verify.sh
~~~

脚本在新的临时目录中重编项目的八个证明模块。当前机器复用已经安装的 Lean 4.19.0 和锁定版本的 mathlib。在其他机器上需要可用的 Lean 工具链管理器和网络，脚本会用 Lake 获取锁定依赖及其缓存。也可以在本目录直接运行：

~~~sh
lake exe cache get
lake build Relativity
lake env lean --run KernelCheck.lean
~~~

[KernelCheck.lean](KernelCheck.lean) 在只导入外部依赖的环境中，通过 Lean 的 Environment.replay 把本项目的逻辑声明重新送入内核，检查顶层定理的名称、类型以及重放前后状态。编译器生成的运行时代码单独计数。顶层定理的公理依赖由 Lean 的 #print axioms 输出。
