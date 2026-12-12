# 无限 Rees 矩阵半群上的完全映射

[英文主页](README.md) · [数学说明与证明思路](NOTE.md) · [结论与 Lean 声明逐条对照](CLAIMS.md) · [优先权检索](PRIORITY.md) · [实测记录](verification/check.txt)

研究起点是 Araújo、Bentz、Cameron、Hendrey 和 Kinyon 于 2026 年 8 月 25 日提交的[论文第 59 页问题 15.2](https://arxiv.org/pdf/2608.25092v1#page=59)。本项目给出其中无限 Rees 矩阵半群带零和无零两种情形的存在判据，并回答主因子归约的部分问题。一般无限正则半群和一般无限逆半群的完整分类仍未在这里解决。

对半群 $S$，如果 $f:S\to S$ 和 $x\mapsto xf(x)$ 都是双射，就称 $f$ 为完全映射。可以把它想成在乘法表的每一行选一格，要求每一列恰好用一次，每种乘积也恰好得到一次。

## 带零情形的完整判据

设 $G$ 是任意群，$I,\Lambda$ 是非空集合。矩阵 $P$ 的行用 $\Lambda$ 编号，列用 $I$ 编号。矩阵元素是群元素或另加的零。半群的非零元素写作 $(i,g,\lambda)$。两个非零元素 $(i,g,\lambda)$ 和 $(j,h,\mu)$ 相乘时，如果 $P_{\lambda j}=0$，乘积就是零。否则乘积为 $(i,gP_{\lambda j}h,\mu)$。零是吸收元。

令 $a=|I|$、$b=|\Lambda|$、$q=|G|$。假设整个半群无限。[主定理](InfiniteCM/Classification.lean#L69)说明，完全映射存在的充要条件是每行每列都有非零项，同时满足下表对应的条件。

| 规模关系 | 附加条件 |
| --- | --- |
| 群的基数不小于两个指标集的基数 | 无 |
| $a>b$ 且 $a>q$ | 每行都有 $a$ 个非零项 |
| $b>a$ 且 $b>q$ | 每列都有 $b$ 个非零项 |
| $a=b=\kappa>q$ | 同时通过下述两项检验 |

最后一行中，对每个基数 $c<\kappa$ 都要求以下两点成立。

1. 任意删去少于 $\kappa$ 列，至少有 $c$ 个不同的二元组 $(\lambda,g)\in\Lambda\times G$，使得第 $\lambda$ 行仍有非零项。
2. 任意删去少于 $\kappa$ 行，至少有 $c$ 个不同的二元组 $(i,h)\in I\times G$，使得第 $i$ 列仍有非零项。

这里必须保留“对每个 $c<\kappa$”的量词。计数对象是带群标记的行或列。形式化定义见 [`Room`](InfiniteCM/Grid.lean#L18)。

**特别地，若行和列都可数无限、群有限**，则除了每行每列都有非零项，还须且只须有限多行与有限多列合起来无法覆盖全部非零项。[可数版定理](InfiniteCM/Classification.lean#L111)和[两个例子](InfiniteCM/Examples.lean)都已证明。

* 只有第 0 行和第 0 列上的位置取群单位元，其余为零。每行每列都非空，但整个半群有完全映射当且仅当群是无限群。
* 第 $\lambda$ 行只有第 $\max(\lambda-1,0)$ 列取群单位元。前两行都只能选第 0 列，所以无法为各行选出互不相同的非零列。相应半群对任意有限群都有完全映射。

**无零情形**以群元素填满矩阵，且不另加吸收元。[`ordinary`](InfiniteCM/Classification.lean#L98)证明每个这样的无限半群都有完全映射。已有文献中的群定理和有限分块构造也能推出这一结论。

## 主因子为何不足以判定全局存在性

按原论文第 11–12 页的约定，生成同一双边主理想的元素属于同一 $\mathcal J$ 类。给每一类添加一个零，并把离开本类的乘积设为零，就得到相应的主因子。

取 $\mathbb Z\times C_2$，第一坐标取较小值，第二坐标做异或。记 $p(n)$ 为 $n$ 除以 2 的余数。下面的映射是一个完全映射。

$$f(n,0)=(n+1,p(n)),\qquad f(n,1)=(n-1,1-p(n)).$$

每个整数层却都对应同一种没有完全映射的三元主因子。换成逆序自然数作层集后，层集有最大元，整个半群也没有完全映射。[反例及配对定理](InfiniteCM/Factors.lean#L321)证明了两者都是可数无限交换逆半群，主因子可以一一配对且对应因子同构。配对没有要求保持不同类之间的序。

所有主因子有完全映射仍可[拼出全局完全映射](InfiniteCM/Factors.lean#L77)。[两个补充判据](InfiniteCM/Chains.lean)还给出了恢复逆向推论的充分条件。其中一个条件是每个类都有限，且不存在以全体整数为指标、每一步都严格下降的双边主理想链。

## 核验与优先权

准备好 Git、Python 3.10 或更高版本和 [elan](https://github.com/leanprover/elan)，在新的检出目录运行以下命令。

```sh
git clone https://github.com/QingCaiA/infinite-complete-mappings.git
cd infinite-complete-mappings
lake exe cache get
python verify.py
```

[通过记录](verification/check.txt)使用 Lean 4.19.0，依赖由 [Lake 清单](lake-manifest.json)锁定。15 个本地模块构建通过，51 条公开定理逐条打印声明和公理。全部 161 条不同的本地声明都通过内核重放，包含 118 条定理声明。全量传递公理依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。重放使用同一个 Lean 内核，信任锁定的外部依赖。

本项目由 AI 辅助完成，未经过同行评审。2026 年 12 月 12 日的[逐项检索](PRIORITY.md)把数学结论、证明方法、首次形式化分开比较。带零的任意无限基数判据、主因子反例与链条件未检出相同完整结果。无零结论、主因子拼合和无限群定理均有直接的文献基础。检索存在覆盖盲区，无法据此确认全球首创。
