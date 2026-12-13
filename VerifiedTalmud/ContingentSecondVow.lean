import VerifiedTalmud.Catalog

namespace Talmud.ContingentSecondVow
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:3:6.
MODELING: Compare Yose’s implication for the second woman with the exemption attributed to Simeon on an irregular undertaking. The twenty-day analogy remains conditional. -/

def linked (first : Prop) (second : Prop) := first → second

def exempted (p : Person) (second : Prop) (irregular : Prop) := p=«shimon-bar-yochai» ∧ (irregular → ¬second)

theorem conflict (first : Prop) (second : Prop) (irregular : Prop) : first → irregular → ¬(linked first second ∧ exempted «shimon-bar-yochai» second irregular) := by
  unfold linked exempted at *
  grind

theorem roomForAgreement (first : Prop) (second : Prop) (irregular : Prop) : irregular → (linked first second ∧ exempted «shimon-bar-yochai» second irregular ↔ ¬first ∧ ¬second) := by
  unfold linked exempted at *
  grind

end Talmud.ContingentSecondVow
