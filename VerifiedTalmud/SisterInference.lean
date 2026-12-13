import VerifiedTalmud.Catalog

namespace Talmud.SisterInference
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:16:1–2.
MODELING: Compare the deceased waiting widow in Jacob’s report of Eleazar with the contrast after halitzah. -/

def caseData (r p : Person) (released sister mother : Prop) := r=«rabbi-yaakov-b-acha» ∧ p=«rabbi-elazar-b-pedat» ∧ sister ∧ (mother ↔ ¬released)

theorem gap (a s m : Prop) (h : caseData «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» a s m) : ¬(s → ¬m) ↔ ¬a := by
  unfold caseData at *
  grind

theorem pair (s m t n : Prop) (a : caseData «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» False s m) (b : caseData «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» True t n) : (s ↔ t) ∧ ¬(m ↔ n) := by
  unfold caseData at *
  grind

end Talmud.SisterInference
