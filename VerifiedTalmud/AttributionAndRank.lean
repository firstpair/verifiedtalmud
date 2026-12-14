import VerifiedTalmud.Catalog

namespace Talmud.AttributionAndRank
open Catalog
set_option autoImplicit false

def reading (p : Person) (a r l : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((r → l) ∧ a)

theorem credit (a r l : Prop) (x : reading «rabbi-eliezer-b-hyrcanus» a r l) (h : r) : l ∧ ¬(a → ¬l) := by
  unfold reading at *
  grind

theorem direction (a : Prop) : (reading «rabbi-eliezer-b-hyrcanus» a False True ∧ reading «rabbi-eliezer-b-hyrcanus» a False False) ↔ a := by
  unfold reading at *
  grind

end Talmud.AttributionAndRank
