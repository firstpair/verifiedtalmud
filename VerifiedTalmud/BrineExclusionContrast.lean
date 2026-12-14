import VerifiedTalmud.Catalog

namespace Talmud.BrineExclusionContrast
open Catalog
set_option autoImplicit false

def buy (p : Person) (b s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (¬s ∧ ¬b)

theorem gap (b s : Prop) : (¬s ∧ ¬buy «rabbi-eliezer-b-hyrcanus» b s) ↔ b ∧ ¬s := by
  unfold buy at *
  grind

theorem agreement (b s : Prop) : (buy «rabbi-eliezer-b-hyrcanus» b s ↔ ¬s) ↔ (b → s) := by
  unfold buy at *
  grind

end Talmud.BrineExclusionContrast
