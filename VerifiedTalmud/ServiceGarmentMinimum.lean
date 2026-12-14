import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 138a:4-9. Rabbi Yehoshua ben Levi’s belt reading survives the larger robe and smaller cap objections.
MODEL: Let the garment sizes be ordered cap, belt, robe. The common designation criterion excludes the cap and permits the belt despite potential material differences. An optional robe can only raise the target.
-/
namespace Talmud.ServiceGarmentMinimum
open Catalog

def test (v : Person) (c b r x : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (c<b ∧ b<r ∧ (b≤x ∨ r≤x))

theorem criterion (c b r x : Nat) (h : c<b) (k : b<r) :
    test «rabbi-yehoshua-b-levi» c b r x ∧ x<r ↔ b≤x ∧ x<r := by
  simp [test] at * <;> grind

theorem boundary (c b r x : Nat) (h : test «rabbi-yehoshua-b-levi» c b r x) :
    x-c≥b-c ∧ ¬test «rabbi-yehoshua-b-levi» c b r c := by
  simp [test] at * <;> grind

end Talmud.ServiceGarmentMinimum
