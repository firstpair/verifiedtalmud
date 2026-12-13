import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:6. Yoḥanan and Jonathan stop the reader for adding praise to the fixed formula.
MODEL: Track only additions and assume no deletion from the original. Partition new words before and after an internal break.
-/
namespace Talmud.BlessingInterpolations
open Catalog

def test (v : Person) (fixedPart before after spoken : Nat) := v=«rabbi-yochanan-b-napacha» ∧ spoken=fixedPart+before+after ∧ spoken≤fixedPart

theorem criterion (f b a s : Nat) :
    test «rabbi-yochanan-b-napacha» f b a s ↔ s=f ∧ b=0 ∧ a=0 := by
  simp [test] at * <;> grind

theorem boundary (f b a s : Nat) :
    test «rabbi-yochanan-b-napacha» f b a s ↔ test «rabbi-yochanan-b-napacha» f (b+a) 0 s := by
  simp [test] at * <;> grind

end Talmud.BlessingInterpolations
