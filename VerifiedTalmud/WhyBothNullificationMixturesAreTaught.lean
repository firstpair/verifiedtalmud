import VerifiedTalmud.Catalog
/-! 97a:19–20. True selects a mixture of two sacred grades. Compare coverage of both cases with the first restricted hypothesis. Model the reverse conjecture separately. Hold the requisite amounts fixed. -/
namespace Talmud.WhyBothNullificationMixturesAreTaught
open Catalog

def paragraph19 : List String := ["צריכי", "דאי", "תנא", "קדשים", "וחולין", "ה\"א", "חולין", "הוא", "דמבטלי", "קדשים", "דלאו", "מינייהו", "אבל", "קדשי", "קדשים", "וקדשים", "קלים", "אימא", "לא"]
def paragraph20 : List String := ["ואי", "תנא", "קדשי", "קדשים", "וקדשים", "קלים", "ה\"א", "קדשים", "הוא", "דאלימי", "לבטולי", "קדשים", "אבל", "חולין", "אימא", "לא", "צריכא:"]

def words : List String := paragraph19 ++ paragraph20
abbrev taught (ordinary sacred mixtureSacred : Bool) := if mixtureSacred then sacred else ordinary

theorem textualCase (m : Bool) :
    ((words.drop 6).take 6 = ["חולין", "הוא", "דמבטלי", "קדשים", "דלאו", "מינייהו"] ∧
     (words.drop 12).take 7 = ["אבל", "קדשי", "קדשים", "וקדשים", "קלים", "אימא", "לא"]) ∧
    (taught true true m ≠ taught true false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 26).take 10 = ["קדשים", "הוא", "דאלימי", "לבטולי", "קדשים", "אבל", "חולין", "אימא", "לא", "צריכא:"]) ∧
    (taught true true m ≠ taught false true m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhyBothNullificationMixturesAreTaught
