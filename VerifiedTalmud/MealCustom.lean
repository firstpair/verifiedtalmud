import VerifiedTalmud.Catalog

namespace Talmud.MealCustom
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:7:1–2.
MODELING: Compare the local food preference reports of Rav and Lakish. The local predicate describes their respective nonbread items independently. -/

def primary (p : Person) (morsels other : Prop) := (p=rav ∧ morsels) ∨ (p=«rabbi-shimon-b-lakish» ∧ other)

theorem joint (a b : Prop) : primary rav a b ∧ primary «rabbi-shimon-b-lakish» a b ↔ a ∧ b := by
  have ne : rav ≠ «rabbi-shimon-b-lakish» := by decide
  unfold primary; grind

theorem different (a b : Prop) : ¬(primary rav a b ↔ primary «rabbi-shimon-b-lakish» a b) ↔ ¬(a ↔ b) := by
  have ne : rav ≠ «rabbi-shimon-b-lakish» := by decide
  unfold primary; grind

end Talmud.MealCustom
