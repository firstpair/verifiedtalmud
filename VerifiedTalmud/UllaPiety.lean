import VerifiedTalmud.Catalog

namespace Talmud.UllaPiety
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:4:11.
MODELING: In Ulla’s case Joshua ben Levi invokes the teaching and Elijah challenges its status for the pious. Compare ordinary conformity and the stricter ideal without judging the incident. -/

def distinction (p : Person) (ordinary : Prop) (pious : Prop) := p=«ulla-b-qoshav» ∧ (pious → ordinary)

theorem insufficientDefense  : distinction «ulla-b-qoshav» True True ∧ distinction «ulla-b-qoshav» True False := by
  unfold distinction at *
  grind

theorem failureDirection (ordinary : Prop) (pious : Prop) : distinction «ulla-b-qoshav» ordinary pious → ¬ordinary → ¬pious := by
  unfold distinction at *
  grind

end Talmud.UllaPiety
