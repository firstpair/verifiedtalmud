import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 23a:6. Rabbi Yehuda cites water installations and Rabbi Akiva dispenses with all of them in the stated size range.
MODEL: Restrict to the square range and compare sufficiency of the named features with permission without them. Let u represent the stated seventy cubits and remainder in common units. Do not infer a rule for every larger enclosure.
-/
namespace Talmud.CisternFreeCarrying
open Catalog

def test (v : Person) (f : Prop) (d u : Nat) := d≤u ∧ (v=«rabbi-akiva» ∨ v=«rabbi-yehudah-b-ilai» ∧ f)

theorem criterion (f : Prop) (d u : Nat) :
    (test «rabbi-akiva» f d u ∧ ¬test «rabbi-yehudah-b-ilai» f d u) ↔ d≤u ∧ ¬f := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

theorem boundary (f : Prop) (d u k : Nat) (h : test «rabbi-akiva» f d u) :
    (test «rabbi-akiva» f (d+k) u ∧ ¬test «rabbi-yehudah-b-ilai» f (d+k) u) ↔ ¬f ∧ k≤u-d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

end Talmud.CisternFreeCarrying
