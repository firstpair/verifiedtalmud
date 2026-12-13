import VerifiedTalmud.Catalog

namespace Talmud.FigScope
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:6:2.
MODELING: For the added grape phrase, compare unity of vow under Ishmael with unity of prohibition under Akiva. Inputs supply those disputed grammatical judgments. -/

def figScope (p : Person) (oneVow : Prop) (oneBan : Prop) :=
 (p=«rabbi-yishmael-b-elisha» ∧ (oneVow)) ∨ (p=Person.akiva ∧ (oneBan))

theorem contrast (oneVow : Prop) (oneBan : Prop) : figScope «rabbi-yishmael-b-elisha» oneVow oneBan ∧ ¬figScope Person.akiva oneVow oneBan ↔ oneVow ∧ ¬oneBan := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  unfold figScope; grind

theorem intersection (oneVow : Prop) (oneBan : Prop) : (figScope «rabbi-yishmael-b-elisha» oneVow oneBan ↔ figScope Person.akiva oneVow oneBan) ↔ (oneVow ↔ oneBan) := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  unfold figScope; grind

end Talmud.FigScope
