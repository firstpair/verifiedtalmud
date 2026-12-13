import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 9b:3. The anonymous rule completes half units while Rabbi Shimon exempts the unconventional vows.
MODEL: Consider separate vows of one or three half-tenths. Sum the examples independently, with x and y counts and t in whole tenths. The flag selects Rabbi Shimon’s exemption against completion.
-/
namespace Talmud.HalfTenthVowTotals
open Catalog

def test (v : Person) (b : Prop) (x y t : Nat) := v=«shimon-bar-yochai» ∧ ((b ∧ t=0 ∨ ¬b ∧ t=x+2*y))

theorem criterion (x y t : Nat) (q : test «shimon-bar-yochai» False x y t) :
    2*t-(x+3*y)=x+y := by
  simp [test] at * <;> omega

theorem boundary (x y t : Nat) (q : test «shimon-bar-yochai» False x y t) :
    test «shimon-bar-yochai» True x y t ↔ x=0 ∧ y=0 := by
  simp [test] at * <;> omega

end Talmud.HalfTenthVowTotals
