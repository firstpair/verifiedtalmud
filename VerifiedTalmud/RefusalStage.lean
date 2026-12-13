import VerifiedTalmud.Catalog

namespace Talmud.RefusalStage
open Catalog
set_option autoImplicit false

def report (p : Person) (b m r : Prop) := p=«rabbi-yonah» ∧ (b ∧ ¬m ∧ (r → m))

theorem reconsider (b m r : Prop) (x : report «rabbi-yonah» b m r) : ¬r ∧ ¬(b → m) := by
  unfold report at *
  grind

theorem conflict (b r : Prop) : (report «rabbi-yonah» b True r ∨ report «rabbi-yonah» b False r) ↔ b ∧ ¬r := by
  unfold report at *
  grind

end Talmud.RefusalStage
