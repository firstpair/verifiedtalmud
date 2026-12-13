import VerifiedTalmud.Catalog

namespace Talmud.RepeatedDream
open Catalog

/- SOURCE: Berakhot 55b:20.
MODELING: Compare listed dream categories rather than asserting their predictions. The anonymous supplement may overlap any earlier class. -/

def listed (p : Person) (morning : Prop) (fellow : Prop) (internal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (morning ∨ fellow ∨ internal)

def expanded (morning : Prop) (fellow : Prop) (internal : Prop) (repeated : Prop) := morning ∨ fellow ∨ internal ∨ repeated

theorem freshCase (morning : Prop) (fellow : Prop) (internal : Prop) (repeated : Prop) : expanded morning fellow internal repeated ∧ ¬listed «rabbi-yochanan-b-napacha» morning fellow internal ↔ repeated ∧ ¬morning ∧ ¬fellow ∧ ¬internal := by
  unfold listed expanded at *
  grind

theorem overlap (morning : Prop) (fellow : Prop) (internal : Prop) (repeated : Prop) : listed «rabbi-yochanan-b-napacha» morning fellow internal → (expanded morning fellow internal repeated ↔ expanded morning fellow internal (¬repeated)) := by
  unfold listed expanded at *
  grind

end Talmud.RepeatedDream
