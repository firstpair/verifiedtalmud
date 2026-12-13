import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:1:7. Rabbi Yohanan transmits the four redemptions and Rabbi Yehoshua ben Levi cites Pharaoh’s four cups.
MODEL: Treat the two counts as alternatives, each applied once to the whole set, with no cumulative requirement.
-/
namespace Talmud.CupCorrespondences
open Catalog

def test (v : Person) (r p n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ n=r ∧ r=4 ∨ v=«rabbi-yehoshua-b-levi» ∧ n=p ∧ p=4

theorem criterion (r p n : Nat) (h : test «rabbi-yochanan-b-napacha» r p n) (q : test «rabbi-yehoshua-b-levi» r p n) :
    r=p ∧ n<r+p ∧ r+p=2*n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (r p n : Nat) :
    test «rabbi-yochanan-b-napacha» r p n ∧ test «rabbi-yehoshua-b-levi» r p n ↔ r=4 ∧ p=4 ∧ n=4 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.CupCorrespondences
