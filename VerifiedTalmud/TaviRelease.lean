import VerifiedTalmud.Catalog

namespace Talmud.TaviRelease
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:10:2.
MODELING: Gamliel bar Avina asks whether Rabban Gamliel’s search for grounds to free Tavi implies general permission. Mana infers the contrary. Model the implicit behavioral premise separately from the observed absence of earlier release. -/

def question (asker actor subject : Person) (permitted ready earlier : Prop) :=
  asker=«rebbi-gamliel-b-avina» ∧ actor=«rabban-gamliel» ∧ subject=«tavi» ∧
  ¬earlier ∧ (permitted → ready → earlier)

theorem inference (p r e : Prop)
    (h : question «rebbi-gamliel-b-avina» «rabban-gamliel» «tavi» p r e) :
    r → ¬p := by
  unfold question at h
  grind

theorem necessity (r : Prop) :
    (∀ p e, question «rebbi-gamliel-b-avina» «rabban-gamliel» «tavi» p r e → ¬p) ↔ r := by
  constructor
  · intro h
    have x := h True False
    simp [question] at x
    exact x
  · intro h p e x
    exact inference p r e x h

theorem alternative :
    question «rebbi-gamliel-b-avina» «rabban-gamliel» «tavi» True False False := by
  simp [question]

end Talmud.TaviRelease
