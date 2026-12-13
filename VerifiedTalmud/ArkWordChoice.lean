import VerifiedTalmud.Catalog

namespace Talmud.ArkWordChoice
open Catalog
set_option autoImplicit false

def reading (p : Person) (t x g : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((x ∨ g) ∧ (g → ¬t))

theorem support (t x g : Prop) (a : reading «rabbi-eliezer-b-hyrcanus» t x g) (h : t) : x ∧ ¬g := by
  unfold reading at *
  grind

theorem premise : reading «rabbi-eliezer-b-hyrcanus» False False True ∧ reading «rabbi-eliezer-b-hyrcanus» False True False := by
  unfold reading at *
  grind

end Talmud.ArkWordChoice
