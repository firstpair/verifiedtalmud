import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 4:4:1. Rabbi Eliezer’s elapsed day contrasts with Rabbi Yehoshua’s night followed by day.
MODEL: In the specified three-day case count hours of relief from pain. Assume uniform twenty-four hour days and let d be the delay from onset of relief until the first full night can begin.
-/
namespace Talmud.NightDayCessation
open Catalog

def test (v : Person) (d t : Nat) := d<24 ∧ ((v=«rabbi-eliezer-b-hyrcanus» ∧ 24≤t) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ d+24≤t))

theorem criterion (d t : Nat) :
    test «rabbi-eliezer-b-hyrcanus» d t ∧ ¬test «rabbi-yehoshua-b-hananyah» d t ↔ d<24 ∧ 24≤t ∧ t<24+d := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (t : Nat) :
    (∀ d : Nat, d<24 → test «rabbi-yehoshua-b-hananyah» d t) ↔ 47≤t := by
  constructor
  · intro h
    have z := h 23 (by decide)
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind
  · simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.NightDayCessation
