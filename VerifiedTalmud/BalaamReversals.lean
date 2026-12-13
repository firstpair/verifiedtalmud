import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105b:17. Rabbi Yoḥanan reads Balaam’s blessings as reversals of intended negatives.
MODEL: Test this inference for two themes on which reversal is assumed, without asserting that every blessing has that origin.
-/
namespace Talmud.BalaamReversals
open Catalog

def test (v : Person) (speaker : Person) (wishA wishB saidA saidB : Prop) := v=«rabbi-yochanan-b-napacha» ∧ speaker=«balaam» ∧ (saidA ↔ ¬wishA) ∧ (saidB ↔ ¬wishB)

theorem criterion (a b c d : Prop) (h : test «rabbi-yochanan-b-napacha» «balaam» a b c d) :
    (a ↔ b) ↔ (c ↔ d) := by
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»] at * <;> grind

theorem boundary (a b c d x y : Prop) (h : test «rabbi-yochanan-b-napacha» «balaam» a b c d) (k : test «rabbi-yochanan-b-napacha» «balaam» x y c d) :
    (a ↔ x) ∧ (b ↔ y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»] at * <;> grind

end Talmud.BalaamReversals
