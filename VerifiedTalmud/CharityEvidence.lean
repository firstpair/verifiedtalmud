import VerifiedTalmud.Catalog

namespace Talmud.CharityEvidence
open Catalog

/- SOURCE: Avodah Zarah 17b:4–8.
MODELING: Treat Hananiah’s distinction between his own charity and Elazar ben Parta’s deeds as adequacy rather than literal absence, following the answer about the Purim distribution. No prediction of outcomes. -/

def adequate (p : Person) (someDeed : Prop) :=
 someDeed ∧ p=«rabbi-elazar-b-parta»
def evidence (p : Person) (someDeed : Prop) :=
 p=«rabbi-hananyah-b-teradyon» ∧ someDeed

theorem contrast (d : Prop) (h : evidence «rabbi-hananyah-b-teradyon» d) : d ∧ ¬adequate «rabbi-hananyah-b-teradyon» d ∧ adequate «rabbi-elazar-b-parta» d := by
  have ne : «rabbi-hananyah-b-teradyon» ≠ «rabbi-elazar-b-parta» := by decide
  unfold adequate evidence at *; grind

theorem separate (d : Prop) : ¬(adequate «rabbi-hananyah-b-teradyon» d ↔ adequate «rabbi-elazar-b-parta» d) ↔ d := by
  have ne : «rabbi-hananyah-b-teradyon» ≠ «rabbi-elazar-b-parta» := by decide
  unfold adequate; grind

end Talmud.CharityEvidence
