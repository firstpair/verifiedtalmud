import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:13:1. Rabbi Akiva reports Rabbi Yehoshua’s contrast between actual collection and illusion.
MODEL: Fix identical visible results. Count cases of real acts separately within the pair.
-/
namespace Talmud.MelonAppearanceContrast
open Catalog

def test (v w : Person) (r i q : Nat) := v=«rabbi-akiva» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (r+i=2 ∧ q=r)

theorem criterion (r i q : Nat) (h : test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» r i q) :
    q=1 ↔ r=i := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (r i q : Nat) (h : test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» r i q) :
    q+i=2 ∧ (q=2 ↔ i=0) := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.MelonAppearanceContrast
