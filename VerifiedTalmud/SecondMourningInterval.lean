import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 26b:13. Rav Mattana and Mar Ukva transmit alternatives of seven or thirty days before adding to an earlier tear.
MODEL: Leave speaker assignment unresolved. Use positive day numbers. Test when a fresh tear is required under the reports.
-/
namespace Talmud.SecondMourningInterval
open Catalog

def test (v : Person) (firstShort : Prop) (day : Nat) := 0<day ∧ (v=«rav-matenah» ∧ (firstShort ∧ day≤7 ∨ ¬firstShort ∧ day≤30) ∨ v=«mar-ukva» ∧ (firstShort ∧ day≤30 ∨ ¬firstShort ∧ day≤7))

theorem criterion (f : Prop) (d : Nat) :
    test «rav-matenah» f d ∧ test «mar-ukva» f d ↔ 1≤d ∧ d≤7 := by
  simp [test,«rav-matenah»,«mar-ukva»] at * <;> grind

theorem boundary (f : Prop) (d : Nat) :
    ¬(test «rav-matenah» f d ↔ test «mar-ukva» f d) ↔ 8≤d ∧ d≤30 := by
  simp [test,«rav-matenah»,«mar-ukva»] at * <;> grind

end Talmud.SecondMourningInterval
