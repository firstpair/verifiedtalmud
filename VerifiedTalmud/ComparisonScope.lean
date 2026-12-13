import VerifiedTalmud.Catalog

namespace Talmud.ComparisonScope
open Catalog
set_option autoImplicit false

def reading (p : Person) (l a c : Prop) := p=«rav-yosef-b-chiyya» ∧ (l ∧ (a → c))

theorem unresolved (l a : Prop) : (reading «rav-yosef-b-chiyya» l a True ∧ reading «rav-yosef-b-chiyya» l a False) ↔ l ∧ ¬a := by
  unfold reading at *
  grind

theorem counterexample (l a : Prop) (x : reading «rav-yosef-b-chiyya» l a False) : ¬ reading «rav-yosef-b-chiyya» l True False ∧ reading «rav-yosef-b-chiyya» l False True := by
  unfold reading at *
  grind

end Talmud.ComparisonScope
