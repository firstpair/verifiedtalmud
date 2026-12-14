import VerifiedTalmud.Catalog

namespace Talmud.HeatingDistinction
open Catalog

/- SOURCE: Shabbat 134b:14–16.
MODELING: Abstract Yosef’s objection as requiring equal preparation timing for an analogy. PriorHeating and caseHeating mark pre-Sabbath preparation for precedent and disputed case respectively. No practical ruling. -/

def condition (p : Person) (priorHeating : Prop) (caseHeating : Prop) (comparable : Prop) := p=«rav-yosef-b-chiyya» ∧ (comparable → (priorHeating ↔ caseHeating))

theorem basisForObjection (priorHeating : Prop) (caseHeating : Prop) (comparable : Prop) : priorHeating → ¬caseHeating → condition «rav-yosef-b-chiyya» priorHeating caseHeating comparable → ¬comparable := by
  unfold condition at *
  grind

theorem insufficientResponse (priorHeating : Prop) : condition «rav-yosef-b-chiyya» priorHeating priorHeating True ∧ condition «rav-yosef-b-chiyya» priorHeating priorHeating False := by
  unfold condition at *
  grind

end Talmud.HeatingDistinction
