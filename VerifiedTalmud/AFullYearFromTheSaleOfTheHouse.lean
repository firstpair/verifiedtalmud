import VerifiedTalmud.Catalog
/-! 47b:23. Model a fixed year length and a sale partway into the year. Compare endpoints without fixing the calendar or leap-year rule. Measure the offset from the common starting point. -/
namespace Talmud.AFullYearFromTheSaleOfTheHouse
open Catalog

def words : List String := ["שנה", "האמורה", "בבתי", "ערי", "חומה", "מנלן", "אמר", "קרא", "(ויקרא", "כה,", "כט)", "עד", "תום", "שנת", "ממכרו", "ממכרו", "שלו", "ולא", "שנת", "של", "מנין", "עולם", "שתי", "שנים", "שבשדה", "אחוזה", "מנלן", "אמר", "קרא", "(ויקרא", "כה", ")", "במספר"]

abbrev expiry62 (sale duration : Nat) := sale + duration
abbrev boundary62 (yearStart duration : Nat) := yearStart + duration

theorem textualCase (s offset y : Nat) :
    ((words.drop 11).take 11 = ["עד", "תום", "שנת", "ממכרו", "ממכרו", "שלו", "ולא", "שנת", "של", "מנין", "עולם"]) ∧
    (offset < y → expiry62 (s+offset) y - boundary62 s y = offset) := by
  refine ⟨by decide, ?_⟩
  unfold expiry62 boundary62
  omega

theorem consequence (s d y : Nat) :
    ((words.drop 15).take 7 = ["ממכרו", "שלו", "ולא", "שנת", "של", "מנין", "עולם"]) ∧
    (expiry62 (s+d) y = boundary62 s y ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold expiry62 boundary62
  omega

end Talmud.AFullYearFromTheSaleOfTheHouse
