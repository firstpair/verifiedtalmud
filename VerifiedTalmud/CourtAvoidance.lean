import VerifiedTalmud.Catalog

namespace Talmud.CourtAvoidance
open Catalog

/- SOURCE: Ketubot 97b:1–4.
MODELING: Compare the two reasons for permitting sales outside court by a widow from betrothal. The objection is answered by distinguishing Shimon's ruling. -/

def courtAvoidance (p : Person) (widow : Prop) (divorced : Prop) :=
 (p=«ulla» ∧ (widow ∨ divorced)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (widow))

theorem contrast (widow : Prop) (divorced : Prop) : courtAvoidance «ulla» widow divorced ∧ ¬courtAvoidance «rabbi-yochanan-b-napacha» widow divorced ↔ divorced ∧ ¬widow := by
  have ne : «ulla» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold courtAvoidance; grind

theorem intersection (widow : Prop) (divorced : Prop) : courtAvoidance «ulla» widow divorced ∧ courtAvoidance «rabbi-yochanan-b-napacha» widow divorced ↔ widow := by
  have ne : «ulla» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold courtAvoidance; grind

end Talmud.CourtAvoidance
