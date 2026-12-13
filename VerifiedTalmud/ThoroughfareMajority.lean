import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:10:4. The analogy reported in Yoḥanan’s name contrasts one resident in an alley with majority reasoning in a thoroughfare.
MODEL: Compare presence with strict majority for the passage’s population example. No general guidance about rescue decisions.
-/
namespace Talmud.ThoroughfareMajority
open Catalog

def test (v : Person) (alley : Prop) (members others : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (alley ∧ 0<members ∨ ¬alley ∧ others<members)

theorem criterion (m n : Nat) :
    test «rabbi-yochanan-b-napacha» True m n ∧ ¬test «rabbi-yochanan-b-napacha» False m n ↔ 0<m ∧ m≤n := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbi-yochanan-b-napacha» True 1 n ∧ ¬test «rabbi-yochanan-b-napacha» False 1 n ↔ 1≤n := by
  simp [test] at * <;> grind

end Talmud.ThoroughfareMajority
