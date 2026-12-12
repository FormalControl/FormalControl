# FormalControl 路线图

> English：[`ROADMAP.md`](ROADMAP.md)。英文页为准，两页在同一次提交内维护。

FormalControl 在 Lean 4 中构建经机器校验的控制理论、信息物理系统（cyber-physical）安全与可认证控制工程基础。本页记录项目现状、后续计划，以及采用外部工作的条件。已验证的内容与各域详情见 [`README.zh-CN.md`](README.zh-CN.md)、[`docs/domains.md`](docs/domains.md) 与 [`PROOFS.md`](PROOFS.md)。

科学范围为 **10 个域**：`Foundations`、`Stability`、`Composition`、`Safety`、`OptimalControl`、`RobustAndAdaptive`、`Estimation`、`CertificateCheckers`、`DigitalImplementation` 与 `Applications`。加上基础设施命名空间 `Megatheorems` 与 `Meta`，共 **12 个登记域**，列于 [`formalization.yaml`](formalization.yaml)，并在 [`ControlPaperLib/Meta/Status.lean`](ControlPaperLib/Meta/Status.lean) 中以枚举形式对应。

### 域的分层

为便于导航，仓库把 10 个科学域（加基础设施命名空间 `Megatheorems` 与 `Meta`）按 [`catalog/schema.yaml`](catalog/schema.yaml) 统一分为四层。[`README.zh-CN.md`](README.zh-CN.md)、[`docs/architecture.md`](docs/architecture.md) 与 [`docs/domains.md`](docs/domains.md) 使用同一分组。分层用于文档与目录组织，检查脚本校验的是 12 个名称的平铺列表。

| 层 | 域 |
|---|---|
| **1. 数学与系统基础** | `Foundations`、`Composition`（加基础设施 `Megatheorems`、`Meta`） |
| **2. 核心控制理论** | `Stability`、`Safety`、`OptimalControl` |
| **3. 不确定性、估计与验证** | `RobustAndAdaptive`、`Estimation`、`CertificateCheckers` |
| **4. 数字实现与信息物理应用** | `DigitalImplementation`、`Applications` |

项目的两个标志性支柱分别是第 3 层的 `CertificateCheckers` 与第 4 层的 `DigitalImplementation`。`DigitalImplementation` 把采样、零阶保持（ZOH）、执行器延迟、输入饱和、事件触发、量化与丢包写成带类型的假设，使关于数字回路的定理必须写明其前提。`CertificateCheckers` 把数值搜索留在可信基之外：外部求解器给出精确有理数据，由 Lean 内核按已证的可靠性定理检查。

---

## 生态定位与上游评估

FormalControl 的设计目标是与 Lean 4 科学生态互操作而不是使其碎片化，同时明确说明哪些内容真正经过检查。这两个目标存在张力，处理办法是一套固定的引入流程，结果公开。

### 引入与独立复现政策

以下规则约束新增依赖、改编代码，以及对上游“已验证”的表述。

1. **许可证与来源。** 上游仓库须有明确的 Apache-2.0、MIT 或 BSD 许可证，并在 `ATTRIBUTION.md` 或 `NOTICE` 中记录固定的 commit SHA。许可证未声明、copyleft 许可证，以及非商用或限制 AI 使用的条款，一律排除。排除是兼容性的技术表述，不是对工作本身的评价。
2. **独立语义审查。** 由与上游项目无关的审查者对照底层控制理论与数学，检查定义与定理陈述，查找隐藏假设、退化定义、未写明的前提与概念漂移。
3. **本地复现与内核审计。** FormalControl 在本地构建固定的 commit 并重新验证：定理类型、定义所在模块、`standard_only` 公理集，以及不含 `sorry`、`admit`、`unsafe`、`implemented_by`、`native_decide`、`import all`、`@[csimp]` 与 `@[extern]`。确实含有 `sorry` 的文件予以排除，不作豁免。
4. **可审计规模。** 体量大到无法有效审查的证明不予合入，无论其多么出色。仓库应保持为读者能够审阅的库。
5. **如实标注状态。** 尚未通过第 1 至 3 步的项目，只标注为“上游报告”，不暗示已验证。已通过但未经同行评审的工作，另标注为预印本。

### 当前依赖

| 上游 | 许可证 | 状态 |
|---|---|---|
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) `v4.36.0` | Apache-2.0 | 固定的基础。commit SHA 在 `lake-manifest.json` 中，预编译 olean 通过 `lake exe cache get` 获取 |

除此之外没有直接依赖。`lake-manifest.json` 中还列有 Mathlib 自身所需的包，FormalControl 不直接使用它们。下文提到的其他项目均为**待评估**，描述以其公开仓库自述为准。这些项目都尚未在此处被独立复现或做内核审计。

### 评估候选

- **控制 — [`AnandGokhale/LeanForControl`](https://github.com/AnandGokhale/LeanForControl)**（Apache-2.0）。其仓库自述为线性系统与控制理论的 Lean 4 与 Mathlib 形式化，源码目录包括 `Analysis`、`Comparison`、`Contraction`、`LinearSystems`、`MatrixAlgebra`、`NeuralNetworks`、`ODEs`、`Stability` 与 `Systems`，无自定义公理，并已证明 Picard–Lindelöf 定理。**边界：** FormalControl 不重新实现 ODE 的存在唯一性与神经网络分析，也不从该项目引入代码。两者在基础 Lyapunov 稳定性与线性系统上主题重叠。FormalControl 按自己的前向解语义（`IsForwardSolutionIci` 等谓词）陈述这些结果，并集中于带类型的数字实现假设、精确有理证书检查器、组合式无源性与小增益，以及采样数据安全。若将来建立桥接，须遵循上述引入政策。
- **通用数学 — [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)**（Apache-2.0）。据报告提供 `PaperLib`（通用数学共享库，目录包括 `Dynamics`、`LinearAlgebra`、`NumericalAnalysis`、`Optimization` 与 `Probability`）及逐篇论文的形式化。**边界：** FormalControl 不重复通用数学，只在 Mathlib 之上形式化控制专有结果。`PaperLib` 把部分著名定理写成带标记、由私有公理支撑的声明。FormalControl 的 `Megatheorems` 命名空间用途相同，但由自己的登记表与检查管理；引入 `PaperLib` 的声明会把其公理带入审计，须遵循引入规则第 3 条。
- **物理与 PDE 工具 — [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib)、[`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas)、[`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean)**（各仓库许可证元数据均为 Apache-2.0）。README 将其列为互操作对象。FormalControl 不依赖它们。任何复用都遵循各仓库自己的许可证与 `NOTICE` 文件，以及上述引入政策。
- **姊妹项目 — [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)**（Apache-2.0）。FormalControl 沿用其文档与审计约定。放热 CSTR 基准是与它的联合基准。FormalControl 不导入 FormalChem：化学专有建模留在那里，这里只保留控制侧模型。
- **配套引擎 — [`FormalControl/FormalControlGen`](https://github.com/FormalControl/FormalControlGen)**。其仓库描述为建立在 FormalControl 之上的组合式控制器综合、数值证书搜索与仿真验证引擎。它在本仓库的可信基之外：它找到的任何结果都只是数据，经 `CertificateCheckers` 接受后才算数。

### 排除项

- **[`duckki/kalman-filter-lean`](https://github.com/duckki/kalman-filter-lean)** 采用 GPL-3.0。其 copyleft 条款与本仓库的 Apache-2.0 分发不兼容，因此不作为依赖，也不作为改编来源。`Estimation` 中的 Kalman 滤波（`IntermittentKalmanFilter.lean`）依据文献独立编写。
- **采用非商用或限制 AI 训练条款的数据集**一律排除，不进入仓库。

### 许可证规范

新增直接代码复用与新的 Lake 依赖，须使用兼容的宽松许可证（Apache-2.0、MIT 或 BSD），并完成上述评估。仅供参考的作品只引用，不复制。每种情况都记录在适用的表或列表中，因此仓库内任一文件的许可状况都可追溯到一条具体陈述。[`AI-POLICY.md`](AI-POLICY.md) 对贡献者给出同一规则。

### FormalControl 不做什么

FormalControl 不是数值求解器、控制器综合工具，也不是对他人成果的封装。它构建被多个结果复用的定义（前向解、比较函数、不变性、无源性、证书），并把每一项数字与物理近似都保留为带类型的假设。只复述单个教科书恒等式的孤立结果，仅在它作为可复用接口的锚点时才被接受。已验证的定理不等于对某个被控对象或硬件设计的确认，它是对所陈述模型的陈述。

---

## 当前进展（`v0.9`）

[`formalization.yaml`](formalization.yaml) 当前登记 **98 个条目**（**86 个 `proved`**，共 **1,135 条内核验证定理**，全部 `standard_only`；**12 个 `statement_audited`**，共 **29 个已审声明**；**20 个陈述文件**由 [`scripts/statement_hashes.json`](scripts/statement_hashes.json) 做 SHA-256 锁定）。Milestone 1 与 Milestone 2 均已完成：`M1-C1`–`M1-C4` 与 `M2-C1`–`M2-C4` 八个论文套件全部登记为 `proved`，零 `sorry`。

| 轨道 | 范围 | 状态 |
|---|---|---|
| **核心库（`ControlPaperLib/`）** | 78 个 `core_library` 模块（`CORE-01`–`CORE-78`，共 40,897 行，**1,106 条**显式公开定理），覆盖全部 **10/10 科学域**加 `Meta`，含 `CertificateCheckers` 与 `DigitalImplementation` 两个支柱。`Megatheorems/registry.yaml` 当前含 0 条公理 | **`proved`**，`standard_only` |
| **Milestone 1**（`v0.1`）— 数字安全、组合稳定性、证书检查器、经典障碍 | `M1-C1` 带延迟与饱和的采样数据 CBF（3 条定理）；`M1-C2` port-Hamiltonian 互联、负反馈无源性与 ISS 小增益（4 条）；`M1-C3` 在 CSTR、微电网下垂模型与机器人安全滤波器上的有理证书检查（4 条）；`M1-C4` Brockett 障碍与三维 Aizerman 反例（5 条）。共 **16 条**主定理 | **`proved`**，`standard_only` |
| **Milestone 2**（`v0.2`，于 `v0.9` 完成）— 事件触发控制、基于观测器的安全、切换系统、tube MPC | `M2-C1` 至 `M2-C4`：四个套件共 **13 条**定理（3 + 3 + 3 + 4）。每个套件先在陈述经跨模型审查并完成 SHA-256 锁定后，于本套件的 `Proof.lean` 中完成证明；证明代码约 800 行，未改动任何已锁定陈述，全部定理在 `standard_only` 下通过内核审计。comparator 文件 `COMP-M2-C1`–`COMP-M2-C4` 重述同一批结论，仍为 `statement_audited` | **`proved`**，`standard_only` |
| **猜想库** | `CONJ-01` 静态输出反馈复杂度，`CONJ-02` 齐次 Lyapunov 次数与 SOS 逆命题，`CONJ-03` 联合谱半径有限性，`CONJ-04` CLF-CBF 相容性。4 个锁定文件，**8 个**已审声明 | **`statement_audited`** |
| **Comparator 挑战** | `COMP-C1`–`COMP-C4`（8 个声明）与 `COMP-M2-C1`–`COMP-M2-C4`（13 个声明）：8 个锁定文件，**21 个**已审声明，以最小导入重述 M1 与 M2 的主要结论 | **`statement_audited`** |
| **Foundation Catalog（`catalog/`）** | 初始 52 个条目中已有 **51 条完整毕业**移入 `formalization.yaml`，`Foundations`、`Stability`、`Composition`、`Safety`、`OptimalControl`、`RobustAndAdaptive`、`Estimation`、`CertificateCheckers` 与 `DigitalImplementation` 九个域已 100% 毕业。当前剩余 **1 个**待形式化经典控制模块（**3 条**目标定理：0 Foundational、0 Intermediate、1 Hard），位于 **1 个**科学域（`Applications`：`CAT-APP-005`，Coron 对一般无漂移系统的整体镇定存在性定理），与 `ControlPaperLib/` 零冲突。见 [`catalog/README.md`](catalog/README.md) | 活跃路线图 |

模块级结果与假设见 [`docs/domains.md`](docs/domains.md)。定理级记录见 [`PROOFS.md`](PROOFS.md)。

## 计划工作

以下各项是意向，不是承诺，未设日期。尚未进入仓库的内容，在 [`docs/domains.md`](docs/domains.md) 与 [`catalog/README.md`](catalog/README.md) 中如实标明。

1. **确定 Milestone 3 的范围。** Milestone 2 已证明完毕，后续套件从两个有据可查的来源中选取，而不是预先宣布：尚未毕业的 Foundation Catalog 条目，以及各套件 annotation sidecar 中记录的局限。已记录的局限包括事件触发驻留时间的保守比较界、观测器误差轨迹的经典解假设、平均驻留时间估计中以零为锚点的切换计数，以及 tube MPC 结论留给使用方的被控对象层面界限（测量误差、执行延迟、有限精度与采样间扰动）。新套件沿用 Milestone 1 与 Milestone 2 的两阶段流程：先由跨模型审查并哈希锁定 `Statement.lean`，只有通过 `standard_only` 内核审计的 `Proof.lean` 才把条目标为 `proved`，在此之前不进入 `PROOFS.md`。
2. **完成最后一个 Foundation Catalog 条目。** 现有全部 78 个 `core_library` 模块均已单独登记并在 `formalization.yaml` 中直接通过内核审计。初始 52 个目录条目中已有 51 条完整毕业；[`catalog/domains/Applications.yaml`](catalog/README.md) 当前仅余 **1 个**待形式化经典模块（`CAT-APP-005`，共 **3 条**目标定理）：Coron 对 $\mathbb{R}^n$ 上一般无漂移 LARC 系统的整体镇定存在性定理，已收窄为 `UnicycleTimeVaryingStabilization.lean` 未覆盖的部分。目录条目避免与公开 Lean 仓库重复。每个毕业模块置于 `ControlPaperLib/` 下，由 `lakefile.toml` 中的 `ControlPaperLib.+` glob 构建，并在同一次 PR 中登记至 `formalization.yaml`（`status: proved`、`axioms: standard_only`）、更新 `PROOFS.md`，且从 `catalog/` 移除（或收窄为不冲突的后续模块路径）。
3. **消除 `M1-C4` 的前提缺口。** 连续 Brockett 障碍把 `BrouwerInwardSurjectivity` 作为显式前提。证明它，或改用库中已有的结果替代，即可删去该 `premise_gaps` 项。`M1-C4` 中的其他结果是无条件的。
4. **如实维护猜想库。** 四个猜想保持为开放陈述。新增猜想须先经陈述审查；在证明或反证通过内核审计之前，不把任何猜想描述为已解决。
5. **使用孵化命名空间。** `ControlPaperLibAlpha/` 用于实验性模块。稳定核心不得导入它；模块只有满足 [`docs/architecture.md`](docs/architecture.md) 中的核心保证后，才提升到 `ControlPaperLib/`。
6. **形式化外部求解器的交接格式。** `FormalControlGen` 在 Lean 之外搜索控制器与证书，其返回值在被某个 `CertificateCheckers` 模块接受之前一律是不可信数据。待做的工作是一套有文档、有版本的交接格式——精确有理证书数据，加上它所要解除的条目标识——使求解器的输出无需为每个项目单独写脚本即可检查。求解器代码不进入本仓库。
7. **除非必要，保持 `Megatheorems` 为空。** 上游教科书结果只有在附带出处、理由与审查记录，并有消除计划时，才可登记为公理。

## 参与贡献

[`CONTRIBUTING.md`](CONTRIBUTING.md) 列出欢迎的贡献类型。[`AI-POLICY.md`](AI-POLICY.md) 给出完整性规则，对人工与 AI 辅助的工作同样适用：声称已证明的结果零 `sorry`、对传递依赖的公理审计（`#print axioms`）、已锁定的陈述不可变、显式的数字与物理假设，以及许可证规范。新增陈述、comparator 或猜想文件的 pull request，必须在同一次变更中把其摘要登记到 `scripts/statement_hashes.json`，因为 `scripts/check_repo.py` 会拒绝未登记的文件。

