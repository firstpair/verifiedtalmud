import VerifiedTalmud.Catalog

namespace Talmud.HonorVows
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:3:1–2.
MODELING: Consider Jeremiah’s reading through Meir, modeling the outstanding restriction until satisfaction apart from the three excuses. The competing account based on honor remains separate. -/

def bound (reader authority : Person) (gave ill child river : Prop) := reader=«rabbi-yirmeyah» ∧ authority=«rabbi-meir» ∧ ¬(gave ∨ ill ∨ child ∨ river)

theorem change (g i c : Prop) : ¬bound «rabbi-yirmeyah» «rabbi-meir» g i c True ∧ bound «rabbi-yirmeyah» «rabbi-meir» g i c False ↔ ¬g ∧ ¬i ∧ ¬c := by
  unfold bound at *
  grind

theorem excused (i c : Prop) : ¬bound «rabbi-yirmeyah» «rabbi-meir» False i c False → i ∨ c := by
  unfold bound at *
  grind

end Talmud.HonorVows
