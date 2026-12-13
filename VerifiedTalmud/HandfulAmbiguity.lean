import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 100a:17-18. Rabbi Meir speaks of measure for measure. Rabbi Yehoshua challenges a literal comparison of handfuls.
MODEL: Compare a fixed volume with one corresponding larger unit. These are interpretations under examination, without assigning a physical divine size.
-/
namespace Talmud.HandfulAmbiguity
open Catalog

def test (v : Person) (offered larger returned : Nat) := v=«rabbi-meir» ∧ returned=offered ∨ v=«rabbi-yehoshua-b-hananyah» ∧ returned=larger ∧ offered<larger

theorem criterion (g l a b : Nat) (h : test «rabbi-meir» g l a) (k : test «rabbi-yehoshua-b-hananyah» g l b) :
    a<b ∧ b-a=l-g := by
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (g l a b x : Nat) (h : test «rabbi-meir» g l a) (k : test «rabbi-yehoshua-b-hananyah» g l b) :
    (a≤x ∧ ¬b≤x) ↔ g≤x ∧ x<l := by
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.HandfulAmbiguity
