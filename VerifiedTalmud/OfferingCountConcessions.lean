import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 4b:1. Rabbi Yishmael and Rabbi Yehuda are both reported to concede one offering within the respective comparisons.
MODEL: Test a proposed multiple-offering reading against each concession for a single occasion, keeping distinct grounds separate.
-/
namespace Talmud.OfferingCountConcessions
open Catalog

def test (v : Person) (n : Nat) := (v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-yehudah-b-ilai») ∧ n=1

theorem criterion (n : Nat) (h : 1<n) :
    ¬test «rabbi-yishmael-b-elisha» n ∧ ¬test «rabbi-yehudah-b-ilai» n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (n m : Nat) (h : test «rabbi-yishmael-b-elisha» n) (q : test «rabbi-yehudah-b-ilai» m) :
    n=m ∧ n+m≠n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OfferingCountConcessions
