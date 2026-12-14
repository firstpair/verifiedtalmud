import VerifiedTalmud.Catalog

namespace Talmud.InterestExceptions
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:1:7.
MODELING: Treat interest as the classification in the opening statements and prohibition as the practical ruling. Compare the discounted debt with the second transaction described as evasion. -/

def discount (label : Prop) (barred : Prop) := label ∧ ¬barred

def evasion (label : Prop) (barred : Prop) := ¬label ∧ barred

theorem differentFailures (label : Prop) (barred : Prop) : (discount label barred → ¬(label → barred)) ∧ (evasion label barred → ¬(barred → label)) := by
  unfold discount evasion at *
  grind

theorem recognizingDivergence (label : Prop) (barred : Prop) : ¬(label ↔ barred) ↔ (discount label barred ∨ evasion label barred) ∧ ¬(discount label barred ∧ evasion label barred) := by
  unfold discount evasion at *
  grind

end Talmud.InterestExceptions
