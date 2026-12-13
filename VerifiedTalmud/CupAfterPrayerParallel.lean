import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 33b:1. Rava compares Havdala after prayer to Kiddush after prayer.
MODEL: In a pair of cases where prayer has already been recited, k and h denote performance over a cup. The positive precedent and analogy are independent premises. Test satisfaction of the two requirements.
-/
namespace Talmud.CupAfterPrayerParallel
open Catalog

def test (v : Person) (a k h : Prop) := v=«rava» ∧ (k ∧ (a → (h ↔ k)))

theorem criterion (k h : Prop) :
    test «rava» False k h ∧ ¬test «rava» True k h ↔ k ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (a k : Prop) :
    (test «rava» a k True ∧ test «rava» a k False) ↔ k ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.CupAfterPrayerParallel
