import VerifiedTalmud.Catalog

namespace Talmud.RewardReversal
open Catalog
set_option autoImplicit false

def celebrate (p : Person) (l e : Prop) := p=«rav-yosef-b-chiyya» ∧ (l ↔ ¬e)

theorem reversal (l e : Prop) (a : celebrate «rav-yosef-b-chiyya» l e) : celebrate «rav-yosef-b-chiyya» (¬l) (¬e) ∧ ¬celebrate «rav-yosef-b-chiyya» (¬l) e := by
  unfold celebrate at *
  grind

theorem identify (e f : Prop) (a : celebrate «rav-yosef-b-chiyya» False e) (b : celebrate «rav-yosef-b-chiyya» True f) : e ∧ ¬f ∧ ¬(e ↔ f) := by
  unfold celebrate at *
  grind

end Talmud.RewardReversal
