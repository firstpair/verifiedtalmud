import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:3:2. Rabbi Immi requires each tabernacle plank to return to its own north or south side.
MODEL: Let n and s count the original planks on each side. Model transfers x from north and y from south with no lost planks. Test the individual-side rule against preservation of side totals alone.
-/
namespace Talmud.PlankSidePreservation
open Catalog

def test (v : Person) (u : Prop) (n s x y : Nat) := v=«rabbi-ammi» ∧ (x≤n ∧ y≤s ∧ n-x+y=n ∧ s-y+x=s ∧ (u → x+y=0))

theorem criterion (n s x y : Nat) :
    test «rabbi-ammi» False n s x y ∧ ¬test «rabbi-ammi» True n s x y ↔ x=y ∧ 0<x ∧ x≤n ∧ x≤s := by
  simp [test] at * <;> grind

theorem boundary (n s : Nat) :
    (test «rabbi-ammi» False n s 1 1 ↔ 0<n ∧ 0<s) ∧ ¬test «rabbi-ammi» True n s 1 1 := by
  simp [test] at * <;> grind

end Talmud.PlankSidePreservation
