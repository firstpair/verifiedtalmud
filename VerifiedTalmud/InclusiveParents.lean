import VerifiedTalmud.Catalog

namespace Talmud.InclusiveParents
open Catalog

/- SOURCE: Shevuot 27a:14–16.
MODELING: Yoshiah invokes the extra wording to include either parent. Yonatan reads inclusion directly from the conjunction. Model the extra wording as optional for comparison. -/

def inclusiveParents (p : Person) (father : Prop) (mother : Prop) (extra : Prop) :=
 (p=«rabbi-yoshiah» ∧ ((father ∧ mother) ∨ (extra ∧ (father ∨ mother)))) ∨ (p=«rabbi-yonatan» ∧ (father ∨ mother))

theorem contrast (father : Prop) (mother : Prop) (extra : Prop) : inclusiveParents «rabbi-yonatan» father mother extra ∧ ¬inclusiveParents «rabbi-yoshiah» father mother extra ↔ ¬extra ∧ ¬(father ↔ mother) := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold inclusiveParents; grind

theorem intersection (father : Prop) (mother : Prop) (extra : Prop) : extra → (inclusiveParents «rabbi-yoshiah» father mother extra ↔ inclusiveParents «rabbi-yonatan» father mother extra) := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold inclusiveParents; grind

end Talmud.InclusiveParents
