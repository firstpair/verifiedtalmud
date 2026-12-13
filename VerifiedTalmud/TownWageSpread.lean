import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 87a:18. Joshua takes the low town wage and the Sages use an intermediate wage.
MODEL: Test the arithmetic midpoint interpretation in doubled units, without choosing a rounding convention.
-/
namespace Talmud.TownWageSpread
open Catalog

def test (v : Person) (low high doubled : Nat) (midpoint : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ low≤high ∧ (midpoint ∧ doubled=low+high ∨ ¬midpoint ∧ doubled=2*low)

theorem criterion (l h a b : Nat) (_h : test «rabbi-yehoshua-b-hananyah» l h a False) (_k : test «rabbi-yehoshua-b-hananyah» l h b True) :
    b-a=h-l := by
  simp [test] at * <;> grind

theorem boundary (l h a : Nat) (_h : test «rabbi-yehoshua-b-hananyah» l h a False) :
    test «rabbi-yehoshua-b-hananyah» l h a True ↔ l=h := by
  simp [test] at * <;> grind

end Talmud.TownWageSpread
