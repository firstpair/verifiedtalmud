import VerifiedTalmud.Catalog

namespace Talmud.FestivalDisagreement
open Catalog

/- SOURCE: Beitzah 7b:22–23.
MODELING: Contrast the proposed disagreement about Rabbi Zeira with the answer requiring shared acceptance. Earth denotes the condition named in Rabba's position. -/

def rabbaTest (p : Person) (accepts : Prop) (earth : Prop) (allows : Prop) := p=«rabbah-b-nachmani» ∧ accepts ∧ (allows ↔ earth)

def joseph (p : Person) (accepts : Prop) (allows : Prop) := p=«rav-yosef-b-chiyya» ∧ accepts ∧ allows

theorem sharedAcceptance (accepts : Prop) (earth : Prop) (allows : Prop) : rabbaTest «rabbah-b-nachmani» accepts earth allows ∧ joseph «rav-yosef-b-chiyya» accepts allows ↔ accepts ∧ earth ∧ allows := by
  unfold rabbaTest joseph at *
  grind

theorem practicalDivergence (accepts : Prop) (earth : Prop) (allows : Prop) : accepts → (¬(rabbaTest «rabbah-b-nachmani» accepts earth allows ↔ joseph «rav-yosef-b-chiyya» accepts allows) ↔ ¬earth) := by
  unfold rabbaTest joseph at *
  grind

end Talmud.FestivalDisagreement
