# annotations/

| sidecar YAML | 字段 |
|---|---|
| 绑定 `formalization.yaml` 条目 | `entry_id` |
| 背景说明 | `background` |
| 物理/数字假设对照 | `physical_assumptions`, `digital_assumptions` |
| 前提缺口 | `premise_gaps` |
| 外部文献参考 | `references` |
| 避重说明 | `overlap_notes` |

字段类型见 [schema.yaml](schema.yaml)。条目的 `annotation` 指向 `annotations/...` 相对路径，与核心 `.lean` 解耦。
