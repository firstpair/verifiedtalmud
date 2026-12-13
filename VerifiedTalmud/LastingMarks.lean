import VerifiedTalmud.Catalog

namespace Talmud.LastingMarks
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:3:1.
MODELING: Separate a lasting mark from a permissible support. Assume the whole support is delivered as required in the examples. Model Yose the Galilean’s exclusions of living things and food. Consider no other invalidating conditions. -/

def valid (p : Option Person) (durable living food : Prop) :=
  durable ∧ (p=none ∨ (p=some «rabbi-yose-hagelili» ∧ ¬living ∧ ¬food))

theorem difference (d l f : Prop) :
    (valid none d l f ∧ ¬valid (some «rabbi-yose-hagelili») d l f) ↔ d ∧ (l ∨ f) := by
  unfold valid
  grind

theorem replace (d l f : Prop) :
    (valid (some «rabbi-yose-hagelili») d False f ∧ ¬valid (some «rabbi-yose-hagelili») d l f)
    ↔ d ∧ l ∧ ¬f := by
  unfold valid
  grind

theorem impossible (l f : Prop) :
    (∀ d, ¬valid (some «rabbi-yose-hagelili») d l f) ↔ l ∨ f := by
  constructor
  · intro h
    have a := h True
    unfold valid at *
    grind
  · unfold valid
    grind

end Talmud.LastingMarks
