# 五项数学证明

## 1　有限群不可约表示的低分歧率分类

在有限群中均匀选取一个元素，比较两个不等价的 $n$ 维不可约复表示。记迹不同的概率为 $t$，特征多项式不同的概率为 $p$。证明在 $n^2t<1$ 时，$n^2t$ 恰可取 $1-1/m$，其中 $m$ 为任意不小于 2 的整数。

在 $n^2p<1$ 时，两种检验对每个群元素给出相同判断。此时 $n^2p=1-1/m$，下表给出全部可实现的分母。

| 维数 $n$ | 允许的 $m$ |
|---|---|
| 2 的幂，含 1 | 任意整数 $m\ge 2$ |
| 3 的正次幂 | 3 |
| $2^a3^b$，$a,b\ge 1$ | 3 或 9 |
| $2^a q^b$，$q\ge 5$ 为素数，$a\ge 0$，$b\ge 1$ | $q$ |
| 至少有两个不同的奇素因子 | 无 |

[分类与实现的 Lean 证明](01-finite-groups/FiniteSpectrum.lean) · [分母表](01-finite-groups/SpectrumTable.lean) · [完整欧拉因子论文](01-finite-groups/L-Full-Euler-factors.pdf) · [Lean 工程](shared/KL-Profile-Lean.zip)

## 2　基域上不同源的阿贝尔簇的最小分歧率

给定数域上两个在该域不同源的 $g$ 维阿贝尔簇，比较它们在共同良约化素位的 Frobenius 迹和剩余域点数。令 $H$ 为不超过 $g$ 的最大形如 $2^a3^b$ 的整数，$Z$ 为不超过 $g$ 的最大 2 的幂，指数均为非负整数。论文求出两种分歧的最小自然密度，并分别构造取等例。

$$
\delta_{\mathrm{tr}}^{\min}=\frac{1}{4H^2},
\qquad
\delta_{\mathrm{pt}}^{\min}=\frac{1}{\max\{4Z^2,3H^2\}}.
$$

[全维数证明](02-isogeny/K-Ground-field-isogeny.pdf) · [表示与素位密度的 Lean 定理](02-isogeny/KPrimes.lean) · [第 1、2 项的幂次及极值证明](shared/KL-Profiles-Proofs.pdf) · [Lean 工程](shared/KL-Profile-Lean.zip)

## 3　高维球面上大指数 Riesz 能量的最优构型

在 $\mathbb R^d$ 的单位球面上放置 $n$ 个点，固定 $d+2\le n<2d$，研究使下式最小的构型。

$$
E_s=\sum_{i<j}\lVert x_i-x_j\rVert^{-s}.
$$

证明在充分大的有限指数下，最优构型由 $n-d$ 对具有共同偏移的点和 $2d-n$ 个两两内积相同的点组成，在正交变换和点的重排下唯一。后续各节研究维数随参数增长时的构型。

[固定维数主证明](03-sphere/003B.md) · [投影与等号条件](03-sphere/004.md) · [渐近下界](03-sphere/005.md) · [固定超额点数](03-sphere/009.md) · [匹配与微扰](03-sphere/011.md)

[高参数极值](03-sphere/016.md) · [中心化核关系](03-sphere/017.md) · [分级截断](03-sphere/018.md) · [增长维数推广](03-sphere/019.md)

## 4　三维时间回路中所有素数底共用的有限例外集

给定三个正整数，令 $P(j)=\prod_{i=1}^3(x_i+j)$。取 $j=1,2,3$ 为行、素数 $q$ 为列，构造赋值矩阵

$$
A_{jq}=\nu_q(P(j))-\nu_q(P(0)).
$$

证明存在一个与取样素数无关的有限例外集。对集合之外的任一三元组，删除任意一列后矩阵仍有秩 3。因此对每个素数底 $p$，由三个 $\log_p(P(j)/P(0))$ 构成的向量的整数倍模 1 在三维环面上均匀分布。

[三轴时间回路证明](04-orbits/OrbitClocks3D.pdf) · [有限例外集定理](04-orbits/UniversalTail.lean) · [Lean 工程](04-orbits/OrbitClocks3D-Lean.zip)

## 5　Selberg 类中约化 Krull 幺半群的除子闭实现

假设黎曼 ζ 函数满足黎曼猜想，证明每个基数不超过连续统的约化 Krull 幺半群都能实现为通常 Selberg 类的除子闭子幺半群。构造通过指定零点重数控制全部可能的因子，从而可以指定原始因子分解的有限长度列表及每种长度的分解数量。

[除子与零点重数的证明](05-selberg/A-Selberg-divisors.pdf)
