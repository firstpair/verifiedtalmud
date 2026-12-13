import VerifiedTalmud.Catalog

namespace Talmud.PriorObligation
open Catalog

/- SOURCE: Arakhin 7a:7–10.
MODELING: Track only Yosef’s distinction between a pending obligation ready for completion and one still requiring preparation. Readiness implies a prior obligation. -/

def attend (p : Person) (prior ready : Prop) := p=«rav-yosef-b-chiyya» ∧ prior ∧ ready

theorem early (r : Prop) : (attend «rav-yosef-b-chiyya» True r ↔ attend «rav-yosef-b-chiyya» False False) ↔ ¬r := by
  unfold attend at *
  grind

theorem impossible : ¬∃ f : Prop → Prop, ∀ r, f True ↔ attend «rav-yosef-b-chiyya» True r := by
  rintro ⟨f,h⟩
  have a:=h True
  have b:=h False
  unfold attend at a b; grind

end Talmud.PriorObligation
