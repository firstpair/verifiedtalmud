import VerifiedTalmud.Catalog

namespace Talmud.ProduceConsumerDispute
open Catalog
set_option autoImplicit false

def evidence (p : Person) (b s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (b ∧ ¬s)

theorem reverse (b s : Prop) (k : s ∧ ¬b) : ¬evidence «rabbi-yehudah-b-ilai» b s ∧ evidence «rabbi-yehudah-b-ilai» s b := by
  unfold evidence at *
  grind

theorem determine (b s : Prop) (h : b ∨ s) (k : ¬(b ∧ s)) : (evidence «rabbi-yehudah-b-ilai» b s ↔ ¬s) ∧ (¬evidence «rabbi-yehudah-b-ilai» b s ↔ s) := by
  unfold evidence at *
  grind

end Talmud.ProduceConsumerDispute
