import VerifiedTalmud.Catalog
/-! 79a:5–6. The flag records that another animal can be hired at that place. The owner argues that reaching this point would have cost a fee in any case. -/
namespace Talmud.DonkeyDiedMidway
open Catalog

def paragraph5 : List String := ["היכי", "דמי", "אי", "דשכיח", "לאגורי", "תרעומות", "מאי", "עבידתיה", "אי", "דלא", "שכיח", "לאגורי", "אגרא", "בעי", "למיתב", "ליה"]
def paragraph6 : List String := ["לעולם", "דלא", "שכיח", "לאגורי", "ומשום", "דאמר", "ליה", "אילו", "בעית", "למיתי", "עד", "הכא", "לאו", "אגרא", "בעית", "למיתב"]

def words : List String := paragraph5 ++ paragraph6
abbrev complaint (canHireAnother : Bool) := !canHireAnother
abbrev mustPay (_canHireAnother : Bool) := true

theorem textualCase (c : Bool) :
    ((words.drop 2).take 6 = ["אי", "דשכיח", "לאגורי", "תרעומות", "מאי", "עבידתיה"]) ∧
    (complaint c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 23).take 9 = ["אילו", "בעית", "למיתי", "עד", "הכא", "לאו", "אגרא", "בעית", "למיתב"]) ∧
    (mustPay c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DonkeyDiedMidway
