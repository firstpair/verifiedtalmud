import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 36b:3. Rabbi Yose and Rabbi Shimon give a two-week maximum.
MODEL: Compare their ceiling to Rabbi Yehuda’s month with length m and e days elapsed. Count a lookback measured in full days from the same starting point in that month under the alternative reading.
-/
namespace Talmud.FortnightLaborLookback
open Catalog

def test (v w : Person) (d : Nat) := v=«rabbi-yose-b-chalafta» ∧ w=«shimon-bar-yochai» ∧ (d≤14)

def attribution3 : List String := ["כמה", "היא", "קישויה", "ר'", "מאיר", "אומר", "אפילו", "ארבעים", "וחמשים", "יום", "רבי", "יהודה", "אומר", "דיה", "חדשה", "ר'", "יוסי", "ור'", "שמעון", "אומרים", "אין", "קישוי", "יותר", "משתי", "שבתות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution3.drop 4).take 2 = ["מאיר", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution3.drop 10).take 2 = ["רבי", "יהודה"]) else
  false

theorem criterion (d e : Nat) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «rabbi-yose-b-chalafta» «shimon-bar-yochai» d ∧ ¬test «rabbi-yose-b-chalafta» «shimon-bar-yochai» (d+e) ↔ d≤14 ∧ 14-d<e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m e : Nat) (p : e≤m) (q : 14<e) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬test «rabbi-yose-b-chalafta» «shimon-bar-yochai» e ∧ test «rabbi-yose-b-chalafta» «shimon-bar-yochai» (e-14) ↔ e≤min 28 m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FortnightLaborLookback
