import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105a:16. Rabbi Yohanan contrasts the single and doubled verbal indications for Balaam and Samson.
MODEL: Count only legs in the interpretation and keep the separate eye claim out of the sum.
-/
namespace Talmud.PairedVerseCounts
open Catalog

def test (v w : Person) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (w=«balaam» ∧ n=1 ∨ w=«samson» ∧ n=2)

theorem criterion (x y : Nat) (h : test «rabbi-yochanan-b-napacha» «balaam» x) (k : test «rabbi-yochanan-b-napacha» «samson» y) :
    x+y=3 ∧ y=2*x := by
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»,«samson»] at * <;> grind

theorem boundary (w z : Person) (x y : Nat) (h : test «rabbi-yochanan-b-napacha» w x) (k : test «rabbi-yochanan-b-napacha» z y) :
    x<y ↔ w=«balaam» ∧ z=«samson» := by
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»,«samson»] at * <;> grind

end Talmud.PairedVerseCounts
