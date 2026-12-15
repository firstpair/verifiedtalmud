import VerifiedTalmud.Catalog
/-! 73a:3–4. The number counts days apart from her time of menstruation; from one up to ten are included. The fourth day is fit both for counting and for ziva; so too the tenth. -/
namespace Talmud.ZivaOnTheTenthDay
open Catalog

def paragraph3 : List String := ["אין", "לי", "אלא", "יום", "אחד", "מנין", "לרבות", "מופלג", "שנים", "שלשה", "ארבעה", "חמשה", "ששה", "ושבעה", "שמונה", "תשעה", "עשרה", "מנין"]
def paragraph4 : List String := ["אמרת", "מה", "מצינו", "ברביעי", "שראוי", "לספירה", "וראוי", "לזיבה", "אף", "אני", "אביא", "העשירי", "שראוי", "לספירה", "וראוי", "לזיבה"]

def words : List String := paragraph3 ++ paragraph4
abbrev daysApart (d : Nat) : Bool := 1 ≤ d && d ≤ 10
abbrev fitForCountingAndZiva (d : Nat) : Bool := daysApart d

theorem textualCase  :
    ((words.drop 5).take 13 = ["מנין", "לרבות", "מופלג", "שנים", "שלשה", "ארבעה", "חמשה", "ששה", "ושבעה", "שמונה", "תשעה", "עשרה", "מנין"]) ∧
    (daysApart 2 = true ∧ daysApart 10 = true ∧ daysApart 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 8 = ["אף", "אני", "אביא", "העשירי", "שראוי", "לספירה", "וראוי", "לזיבה"]) ∧
    (fitForCountingAndZiva 4 = true ∧ fitForCountingAndZiva 10 = fitForCountingAndZiva 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZivaOnTheTenthDay
