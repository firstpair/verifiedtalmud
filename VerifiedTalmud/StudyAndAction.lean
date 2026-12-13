import VerifiedTalmud.Catalog

namespace Talmud.StudyAndAction
open Catalog

/- SOURCE: Yevamot 109b:4–5.
MODELING: Pappa links recognized Torah study to action. Model the proposed reading for someone actually studying, without making claims about reward. -/

def studyAndAction (p : Person) (acts : Prop) (credited : Prop) := p=«rav-pappa» ∧ ((acts → credited) ∧ (¬acts → ¬credited))

theorem criterion (acts : Prop) (credited : Prop) (h : studyAndAction «rav-pappa» acts credited) (c : credited) : acts := by
  unfold studyAndAction at *
  grind

theorem consequence (acts : Prop) (credited : Prop) (a b : Prop) (h : studyAndAction «rav-pappa» acts credited) (k : studyAndAction «rav-pappa» a b) : (credited ↔ b) ↔ (acts ↔ a) := by
  unfold studyAndAction at *
  grind

end Talmud.StudyAndAction
