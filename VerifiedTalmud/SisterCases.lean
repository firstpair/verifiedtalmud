import VerifiedTalmud.Catalog

namespace Talmud.SisterCases
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:6:1–2.
MODELING: Shimon agrees in the specified three-brother case. Compare the unrelated widow’s need for halitza after maamar alone with release after full marriage. Count independent cases of the two kinds. -/

def allReleased (p : Person) (full : Nat) (preliminary : Nat) := p=«shimon-bar-yochai» ∧ (full+preliminary=full)

theorem criterion (full : Nat) (preliminary : Nat) : ¬allReleased «shimon-bar-yochai» full preliminary ↔ 0<preliminary := by
  unfold allReleased at *
  grind

theorem consequence (full : Nat) (preliminary : Nat) (n : Nat) : allReleased «shimon-bar-yochai» (full+n) preliminary ↔ allReleased «shimon-bar-yochai» full preliminary := by
  unfold allReleased at *
  grind

end Talmud.SisterCases
