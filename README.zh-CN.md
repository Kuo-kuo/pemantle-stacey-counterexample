# Pemantle–Stacey 猜想的单边反例

[English](README.md) · [中文论文](paper/main-zh.pdf) · [英文论文](paper/main-en.pdf) · [Lean 入口](lean/Submission.lean)

本仓库整理了论文与 Lean 4 形式化。原图 $G$ 是连通、度数一致有界的简单图，$G^+$ 由 $G$ 加入一条此前不存在的边得到。康复率取 1，以每条定向边的感染率为参数：

$$
\lambda_1(G^+) \le e^{-20} < \frac{51}{50}e^{-20} \le \lambda_1(G).
$$

这个严格间隙针对 Conjecture 5.3 的**全局生存**部分，对固定初始点和任意有限初始感染集的阈值定义均成立；不单独断言局部生存阈值改变。

[paper/](paper/) 包含论文与 LaTeX 源码；[lean/](lean/) 包含正式命题、证明和核查方法。许可证为 [Apache 2.0](LICENSE)。[贡献说明](paper/CREDITS.md)保留了原稿所列署名与分工。
