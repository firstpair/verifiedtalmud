import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 12b:22. Rabbi Yirmeya asks Rabbi Zeira whether deliberate scheduling of festival work can penalize the heirs.
MODEL: Compare a personal sanction with one that survives the planner. Keep deliberate scheduling and the planner’s death as separate conditions. The question remains open.
-/
namespace Talmud.PosthumousWorkPenalty
open Catalog

def test (v : Person) (r p d : Prop) := v=«rabbi-yirmeyah» ∧ (p ∧ (d → r))

theorem criterion (p d : Prop) :
    test «rabbi-yirmeyah» True p d ∧ ¬test «rabbi-yirmeyah» False p d ↔ p ∧ d := by
  simp [test,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (r p : Prop) :
    test «rabbi-yirmeyah» r p False ∧ ¬test «rabbi-yirmeyah» r p True ↔ p ∧ ¬r := by
  simp [test,«rabbi-yirmeyah»] at * <;> grind

end Talmud.PosthumousWorkPenalty
