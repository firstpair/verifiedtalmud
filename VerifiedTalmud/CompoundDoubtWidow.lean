import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75a:9. Rabbi Yehoshua’s reported approval rests on compound uncertainty.
MODEL: Count independent unresolved stages in this lineage question. The permissive argument requires both stages as opposed to a single doubt. No probabilistic assumptions.
-/
namespace Talmud.CompoundDoubtWidow
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ (a≤1 ∧ b≤1 ∧ 2≤a+b)

theorem criterion (a b : Nat) :
    test «rabbi-yehoshua-b-hananyah» a b ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : test «rabbi-yehoshua-b-hananyah» a b) :
    ¬test «rabbi-yehoshua-b-hananyah» (a+b) 0 ∧ ¬test «rabbi-yehoshua-b-hananyah» 0 (a+b) := by
  simp [test] at * <;> grind

end Talmud.CompoundDoubtWidow
