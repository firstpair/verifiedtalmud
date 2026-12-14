import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 89b:11. Rav Huna son of Rav Yehoshua asks to divide the pool after Rav Pappa consumes four shares to his one.
MODEL: Extrapolate only as a hypothetical repeated pattern of whole rounds. Each starts with an equal share of the pool.
-/
namespace Talmud.PooledBreadDepletion
open Catalog

def test (v w : Person) (n r : Nat) := v=«rav-pappa» ∧ w=«rav-huna-b-r-yehoshua» ∧ (5*r≤2*n)

theorem criterion (n r : Nat) (q : test «rav-pappa» «rav-huna-b-r-yehoshua» n r) :
    n<4*r ↔ n-r>2*n-5*r := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (n r : Nat) (q : test «rav-pappa» «rav-huna-b-r-yehoshua» n r) :
    ¬test «rav-pappa» «rav-huna-b-r-yehoshua» n (r+1) ↔ 2*n-5*r<5 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.PooledBreadDepletion
