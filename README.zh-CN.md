# 算术张量几何中的四方精确提取

**本文由 GPT ASTRA 撰写。** GPT ASTRA 是 OpenAI Codex 助手在本项目中的署名。论文、Lean 证明和核验脚本均由该助手编写。StarChaserX 提出研究方向并发布成果。

[English](README.md) · [英文论文 PDF](docs/paper.pdf) · [显式构造](docs/paper.md) · [谱论推导](docs/spectral.md) · [验证指南](docs/verification.md)

四方各自施加一个有理线性映射，目标是在前两方之间提取一个 $m$ 维单位矩阵，同时在后两方之间提取一个 $s$ 维单位矩阵。我们计算每份输入能达到的最大渐近总速率。若前两方共用标签、后两方持有随标签变化的矩阵，则

$$
U=\sum_x e_x\otimes e_x\otimes M_x\ne0,\qquad
r(U)=\log_2\!\left(\sum_x\operatorname{rank}_{\mathbb Q}M_x\right).
$$

所有块使用相同的行列坐标，允许长方形矩阵和零块。允许次指数大小的共享对角辅助张量，或完全不使用外部辅助，最优总速率都相同。无辅助情形还证明了完整序列的极限存在。

## 已形式化的结论

- [受控 Z 张量](CZ.lean)在 [Eto 第 7.6 节](https://arxiv.org/pdf/2612.39031v1#page=46) 的四腿提取率为 $r(-1)=2$。
- [完整参数族](ZeroCorner.lean)的非零有理参数均给出速率 2。将相同的可行条件用于零参数，得到 $\log_2 3$。
- [一般矩阵块定理](Gen.lean)给出秩和公式及无辅助极限。对角块情形只需数出系数矩阵的非零项。
- [有限构造](Gen/CZFinite.lean)给出辅助开销的明确上界。[Gen.cz_2922](Gen.lean)证明用 2,922 份受控 Z 张量就能精确得到两对各 $2^{2197}$ 维的标签，无须外部辅助。

## 复核

安装 [elan](https://lean-lang.org/install/) 和 Python 3.10 或以上版本。在仓库根目录运行

~~~sh
lake exe cache get
lake build
python audit.py
python scripts/run_checks.py
~~~

项目锁定 Lean 4.24.0 和 Mathlib 版本。Python 脚本只使用标准库。公理检查和有限算例的覆盖范围见[验证指南](docs/verification.md)。

## 学术背景

[显式构造](docs/paper.md)给出局部映射、并行插值和逐轮复用过程。渐近公式还可由 [Zhou 的推论 3.5](https://arxiv.org/pdf/2610.34273v2#page=32) 与 Strassen 谱对偶推出，详见[独立谱论推导](docs/spectral.md)。本项目不主张优先权，亦不对映射范数或物理实验成功概率作保证。

[零参数几何研究笔记](docs/zero-corner.md)讨论另一个量，即正方形上的几何泛函。该部分仍属研究草稿，数值常数经过整数运算核验，几何界尚未做 Lean 形式化。
