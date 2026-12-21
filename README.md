# Brauer Levels of Torsors in Hyperelliptic Twist Families

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。所有算术主结论均在数域阿贝尔簇 Tate–Shafarevich 群有限性及指定层实现假设（`P2`，Theorem 1.1 与 Proposition 30.3；文中第 4 节亦从有限性、对偶与互反律直接导出所需的 2-幂实现）下成立，不依赖秩猜想、解析假设或二次特征独立性假设。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). The arithmetic results assume finiteness of Tate–Shafarevich groups over number fields and the prescribed-level realization (`P2`, Theorem 1.1 and Proposition 30.3; Section 4 also derives the needed $`2`$-power realization from finiteness, duality, and reciprocity). No rank conjecture, analytic hypothesis, or quadratic-character independence hypothesis is used.*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（19 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

**共同适用范围 / Common Scope：** 固定数域 $`K`$、整数 $`g \ge 2`$ 及次数 $`2g+1`$ 的可分多项式 $`f \in K[x]`$，其分裂域 $`M`$ 满足 $`\mathrm{Gal}(M/K) = S_{2g+1}`$，记 $`J = \mathrm{Jac}(y^2 = f(x))`$。固定包含全部无穷位、$`2`$ 上方素位、$`J`$ 坏约化位及 $`M/K`$ 分歧位的有限集 $`S`$，且满足 Smith 意义下的 `unpacked` 条件；固定 $`S`$ 上一组全局可实现的局部二次特征。对充分大 $`H`$，对所有匹配该局部特征且满足 $`\prod_{v \notin S,\ \chi\text{ ramified}} Nv \le H`$ 的二次特征 $`\chi`$（允许平凡特征）等权各计一次。记 $`A = J^\chi`$、$`\epsilon \in \{0, 1\}`$ 为该族固定的二 Selmer 维数奇偶性，在 `P2` 下设 $`G = \mathrm{Sha}(A/K)[2^\infty]`$，并按 $`H^1(K, A)`$ 中的 $`A`$-等变同构计数 $`A`$-挠子 $`X_x`$（联合误差为总变差距离，本身不给出无界矩估计）。

* **Theorem 1（完整二幂 Brauer 群逐层精确检出 / The full test）**：对每个扭曲 $`A = J^\chi`$、$`x \in G`$、$`b \ge 0`$（$`n = 2^b`$）与 $`P \in X_x(\mathbb{A}_K)`$，记 $`d_b(x) = \mathrm{ord}(x \bmod 2^b G)`$，令 $`\mathcal{B}_n(X_x) \subseteq \mathrm{Br}(X_x)[n]`$ 为处处来自局部常值类的子群，则

```math
\mathrm{ev}\bigl(P, \mathcal{B}_n(X_x)\bigr) = \frac{1}{d_b(x)}\mathbb{Z}/\mathbb{Z}, \qquad
X_x(\mathbb{A}_K)^{\mathrm{Br}(X_x)[n]} \ne \varnothing \iff x \in nG.
```

  特别地，对非零 $`x \in G`$，首次检出层 $`\min\{b \ge 1 : X_x(\mathbb{A}_K)^{\mathrm{Br}(X_x)[2^b]} = \varnothing\}`$ 恰为 $`1 + \max\{i \ge 0 : x \in 2^i G\}`$（例如在 $`(\mathbb{Z}/8)^2`$ 中周期为 $`2`$ 的类 $`(4, 0)`$ 通过 $`[2], [4]`$ 检验直至 $`[8]`$ 才首次被检出）。证明严格消除了几何二幂 Brauer 不变挠，并利用有理对称 theta 除子给出的真正交替 Cassels–Tate 配对与双曲平面分解消去 Picard 提升歧义，绝不混淆下标子群 $`\mathrm{Br}_n`$ 与完整方括号子群 $`\mathrm{Br}(X_x)[n]`$。

* **Theorem 2（整张周期-层级表与轨迹的联合总变差律 / One joint law）**：记 $`N_{a,b}`$ 为周期恰为 $`2^a`$ 且通过第 $`b`$ 层完整检验的类数，$`w_b = \dim_{\mathbb{F}_2}(G[2] \cap 2^b G)`$，$`\mathcal{T}(G)`$ 为所有非零类完整轨迹 $`(d_b(x))_{b \ge 0}`$ 的多重集。存在仅依赖固定数据的常数 $`c > 0`$，置 $`\eta_H = \exp(-c\sqrt{\log\log\log H})`$，则全部观测项

```math
\Bigl(\mathrm{rk}\,A(K),\ (N_{a,b})_{a \ge 1,\, b \ge 0},\ (w_b)_{b \ge 0},\ \log_2 \#G,\ \mathcal{T}(G)\Bigr)
```

  与交替矩阵核维数 Markov 链 $`(R_j)_{j \ge 1}`$ 诱导的联合律（$`\mathrm{rk} = \epsilon`$，$`N_{a,b}^{\mathrm{model}} = 2^{L_{a,b}} - 2^{L_{a-1,b}}`$，$`L_{a,b} = \sum_{j=b+1}^{b+a}(R_j - \epsilon)`$，$`w_b = R_{b+1} - \epsilon`$，$`\log_2\#G = \sum_{j \ge 1}(R_j - \epsilon)`$）的总变差距离为 $`O(\eta_H)`$。

* **Theorem 3 & Corollary 1（罕见深层概率、条件超额群阶律与独立几何分解 / Deep levels & geometric fluctuation）**：对固定 $`h \ge 1`$，设 $`s = \epsilon + 2h`$、$`q_j = 2^{-j(j-1)/2}`$、$`E_{h,b} = \{w_b \ge 2h\}`$、$`Z_b = \log_2 \#G - 2h(b+1)`$，则对所有 $`b \ge 0`$ 与充分大 $`H`$ 一致成立

```math
\Pr_H(E_{h,b}) = C_s q_s^b + O_s\bigl(q_{s+2}^b + \eta_H\bigr), \qquad
C_s = q_s \prod_{i=1}^s \frac{1 - 2^{1 - 2i}}{1 - 2^{-i}} > 0
```

  （例如 $`h = 1`$ 时偶/奇分支主项分别为 $`(7/12)2^{-b}`$ 与 $`(31/192)8^{-b}`$；$`N_{a,b} > 0`$ 的概率由 $`h = 1`$ 且 $`b \mapsto b + a - 1`$ 给出）。只要条件事件非空，$`\mathcal{L}_H(Z_b \mid E_{h,b})`$ 与极限律 $`\nu_s`$ 的总变差距离为 $`O_s((q_{s+2}/q_s)^b + \eta_H / q_s^b)`$；**Corollary 1** 进一步证明 $`Z_*/2`$ 恰服从独立几何变量之和 $`\sum_{i \ge 0}\mathrm{Geom}(t_s 4^{-i}) + \sum_{i=0}^{h-1}\mathrm{Geom}(t_\epsilon 4^{-i})`$（$`t_j = 2^{-2j-1}`$），在移动阈值下 $`B \subseteq [0, 2(b+1))`$ 上满足精确质量恒等式 $`\Pr(R_{b+1} \ge s,\ Z_b^R \in B) = C_s q_s^b \nu_s(B)`$，且模型误差双向紧。在固定 $`h`$ 相对渐近窗口 $`b \to \infty,\ b = o(\sqrt{\log\log\log H})`$ 内上述渐近均成立。

* **Theorem 4 & Corollary 2（二阶展开、条件总变差精确首项与等待层数 / Second term & waiting time）**：置 $`q = q_s, r = q_{s+2}, u = q_{s+4}`$ 及 $`\Lambda_s = \frac{P(s+2, s) + r - q}{q - r} C_{s+2} > 0`$，有

```math
\Pr_H(E_{h,b}) = C_s q^b - \Lambda_s r^b + O_s(u^b + \eta_H), \qquad
d_{\mathrm{TV}}\bigl(\mathcal{L}_H(\Pi_b \mid E_{h,b}), \mu_s\bigr) \sim d_{\mathrm{TV}}\bigl(\mathcal{L}_H(Z_b \mid E_{h,b}), \nu_s\bigr) \sim \frac{\Lambda_s}{C_s}\left(\frac{r}{q}\right)^b.
```

  **Corollary 2** 给出条件存活后的额外连续通过层数 $`T`$ 趋于几何分布 $`(1 - q)q^k`$ 的精确模型总变差恒等式及实际族渐近（模型中仅零原子可出现负偏差）。

* **Theorem 5（增长宽度下的剩余群 $`2^{b+1}G`$ 渐近无条件化 / Growing width & residual group）**：当 $`h \to \infty`$ 且 $`(\epsilon + 2h)^2(b+1) = o(\sqrt{\log\log\log H})`$（$`b \ge 0`$）时，置 $`L = b + 1`$、$`\rho = \mathrm{rk}\,A(K)`$，给定 $`E_{h,b}`$ 下的三元组 $`(\rho,\ \log_2\#G - 2hL,\ 2^L G)`$ 与同高度**无条件**三元组 $`(\rho,\ \log_2\#G,\ G)`$ 的总变差距离（含第二或第三分量单独比较）精确渐近于

```math
\frac{4}{3}\,t_\epsilon\,4^{-h} \prod_{i \ge 0}\bigl(1 - t_\epsilon\,4^{-i}\bigr).
```

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**165** 个 Lean 源文件（**12,548** 总行；**163** 个证明模块含 `Conventions.lean`、**287** 个显式定义/类型、**847** 份具名定理依赖清单、**2,240** 条独立声明与 **1,650** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 2,240 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化将 Jacobian 构造、上同调/Kummer/Hochschild–Serre/Reciprocity 精确数据、`P2` 有限性、Skorobogatov–Zarhin 几何识别、Creutz 子群约化及 Smith 整序列 $`\ell^1`$ 误差作为透明接口参数（`Levels.Article.Inputs`），在内核中**完整证明**了换位秩障碍与任意挠子上的几何二幂不变挠消失、有限交替群的双曲平面递归分解、Picard 提升消歧与由有限性导出二幂实现（不强依赖命题 30.3 捷径）、完整方括号 $`\mathrm{Br}(X_x)[2^b]`$ 检验与精确评价像、$`S_{2g+1}`$ 不可约性与循环奇偶、周期-层级表 $`N_{a,b}`$ 与轨迹计数、均匀二元交替型计数与精确 Grassmann 因子、根基尾界 $`\le 4q_k`$ 与 $`4q_{s+4} < q_{s+2}`$、首达分解双射、独立几何变量和生成函数唯一性、二阶展开与条件总变差精确首项、增长宽度剩余群总变差渐近以及等待层数推论（详见论文末节与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3
```

校验脚本自动检查全部 **170** 个文件的相对 SHA-256 清单、在临时空目录以 `--trust=0 -DwarningAsError=true` 编译全部 163 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 19 页 A4 论文与 165 个 Lean 4.24.0 源文件（12,548 行，847 条核验证明，2,240 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 19-page A4 preprint and 165 Lean 4.24.0 source files (12,548 lines, 847 audited proofs, 2,240 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
