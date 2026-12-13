import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 48b:6. Rabbi Eliezer names a basket and Rabbi Yehoshua an oven as combining separate loaves for hallah.
MODEL: Compare the two stated routes only. Two positive batches are individually below the threshold t. The relevant common container must bring them to t together.
-/
namespace Talmud.BasketOvenCombination
open Catalog

def test (v : Person) (b o : Prop) (x y t : Nat) := 0<x ∧ 0<y ∧ x<t ∧ y<t ∧ t≤x+y ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ b ∨ v=«rabbi-yehoshua-b-hananyah» ∧ o)

theorem criterion (b o : Prop) (x y t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» b o x y t) :
    (test «rabbi-yehoshua-b-hananyah» b o x y t ↔ o) ∧ t-x≤y := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (x y t k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» True False x y t) :
    test «rabbi-eliezer-b-hyrcanus» True False x (y-k) t ↔ k≤x+y-t := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

end Talmud.BasketOvenCombination
