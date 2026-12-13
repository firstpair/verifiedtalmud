import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 86a:2-3. The discussion contrasts a corrected first clause with assigning the clauses to different authorities.
MODEL: Fix the second attribution to Rabbi Elazar ben Azarya and use purity for his reading of the first.
-/
namespace Talmud.ThirdDayTextRepair
open Catalog

def test (v : Person) (p u : Prop) := v=«rabbi-elazar-b-azaryah» ∧ ((u → p) ∧ (¬u → ¬p))

theorem criterion (p u : Prop) (h : test «rabbi-elazar-b-azaryah» p u) :
    (p ↔ u) := by
  simp [test] at * <;> grind

theorem boundary (p u : Prop) (h : test «rabbi-elazar-b-azaryah» p u) :
    test «rabbi-elazar-b-azaryah» (¬p) (¬u) ∧ ¬test «rabbi-elazar-b-azaryah» (¬p) u := by
  simp [test] at * <;> grind

end Talmud.ThirdDayTextRepair
