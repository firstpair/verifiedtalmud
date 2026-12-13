import VerifiedTalmud.Catalog

namespace Talmud.RecededBlemish
open Catalog
set_option autoImplicit false

def accepted (p : Person) (b m : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (¬b ∨ m)

theorem exception (b : Prop) : (accepted «rabbi-eliezer-b-hyrcanus» b True ∧ ¬ accepted «rabbi-eliezer-b-hyrcanus» b False) ↔ b := by
  unfold accepted at *
  grind

theorem recovered (b m : Prop) (x : ¬ accepted «rabbi-eliezer-b-hyrcanus» b m) : b ∧ ¬m ∧ accepted «rabbi-eliezer-b-hyrcanus» False m := by
  unfold accepted at *
  grind

end Talmud.RecededBlemish
