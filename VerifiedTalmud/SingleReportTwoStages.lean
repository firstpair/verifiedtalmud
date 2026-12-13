import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 6:2:5. Rabbi Yehuda’s nazir example distinguishes one report of the entire episode from prior accepted status and later corroboration.
MODEL: Assume one prior informant, conduct conforming to the reported status and a separate pair for the later warning. Let a mark acceptance by conduct and n count later witnesses. Apply the pair threshold only in this comparison.
-/
namespace Talmud.SingleReportTwoStages
open Catalog

def test (v : Person) (a : Prop) (n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (a ∧ 2≤n)

theorem criterion (a n : Prop) (k : Nat) :
    test «rabbi-yehudah-b-ilai» a k ∧ ¬test «rabbi-yehudah-b-ilai» n k ↔ a ∧ ¬n ∧ 2≤k := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (k : Nat) :
    test «rabbi-yehudah-b-ilai» a (k+1) ∧ ¬test «rabbi-yehudah-b-ilai» a k ↔ a ∧ k=1 := by
  simp [test] at * <;> grind

end Talmud.SingleReportTwoStages
