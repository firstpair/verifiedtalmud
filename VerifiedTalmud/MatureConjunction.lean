import VerifiedTalmud.Catalog

namespace Talmud.MatureConjunction
open Catalog
set_option autoImplicit false

def reading (p : Person) (b w : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (b ∨ w)

theorem scope (b w : Prop) : (reading «rabbi-eliezer-b-hyrcanus» b w ∧ ¬(b ∧ w)) ↔ (b ↔ ¬w) := by
  unfold reading at *
  grind

theorem independence (b w : Prop) : ((reading «rabbi-eliezer-b-hyrcanus» b w ↔ reading «rabbi-eliezer-b-hyrcanus» b (¬w)) ↔ b) := by
  unfold reading at *
  grind

end Talmud.MatureConjunction
