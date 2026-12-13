import VerifiedTalmud.Catalog

namespace Talmud.ChildAgency
open Catalog

/- SOURCE: Yevamot 114a:1–2.
MODELING: Rav Yitzhak bar Bisna is the questioner identified on 113b. Pedat’s advice leads to a broad inference. Abaye’s countermodel allows nonintervention only for the lesser category and leaves the Torah case unresolved. -/

def compatible (critic : Person) (rabbinic broad : Prop) :=
  critic = abaye ∧ (rabbinic ∨ broad)
def advice (questioner responder : Person) (direct broad : Prop) :=
  questioner = «rav-yitzhak-b-bisna» ∧ responder = «rabbi-pedat» ∧ ¬direct ∧ broad

theorem gap (r : Prop) :
    (∀ b, compatible abaye r b → advice «rav-yitzhak-b-bisna» «rabbi-pedat» False b) ↔ ¬r := by
  constructor
  · intro h
    have e := h False
    simp [compatible,advice] at e
    exact e
  · unfold compatible advice
    grind

theorem noCommand (r b : Prop) (h : compatible abaye r b) :
    ¬advice «rav-yitzhak-b-bisna» «rabbi-pedat» True b ∧ (¬b → r) := by
  unfold compatible at h
  unfold advice
  grind

end Talmud.ChildAgency
