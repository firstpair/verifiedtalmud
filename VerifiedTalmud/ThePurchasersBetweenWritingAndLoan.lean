import VerifiedTalmud.Catalog
/-! 12b:22–23. Number Nisan as month one and Tishrei as seven. Work at month resolution with writing effective from the start of month one. Keep the name without choosing a numbered namesake. Assume the transfer deed of Bava Metzia 13a:1 makes the lien effective at writing. -/
namespace Talmud.ThePurchasersBetweenWritingAndLoan
open Catalog

def paragraph22 : List String := ["אלא", "הא", "דתנן", "כותבין", "שטר", "ללוה", "אף", "על", "פי", "שאין", "מלוה", "עמו", "לכתחילה", "היכי", "כתבינהו", "ניחוש", "שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי", "ואתי", "למטרף", "לקוחות", "שלא", "כדין"]
def paragraph23 : List String := ["אמר", "רב", "אסי"]

def words : List String := paragraph22 ++ paragraph23
abbrev priority (written loan sale : Nat) := written ≤ sale ∧ sale < loan
abbrev reply := words.reverse.take 3

theorem textualCase (s : Nat) :
    ((words.drop 16).take 8 = ["שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי"] ∧
     (words.drop 24).take 5 = ["ואתי", "למטרף", "לקוחות", "שלא", "כדין"]) ∧
    (priority 1 7 s ↔ 1 ≤ s ∧ s ≤ 6) := by
  refine ⟨by decide, ?_⟩
  unfold priority
  omega

theorem consequence (w s : Nat) :
    ((words.drop 29).take 3 = ["אמר", "רב", "אסי"]) ∧
    (reply = ["אסי","רב","אמר"] ∧ ¬ priority w w s) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · unfold priority
    omega

end Talmud.ThePurchasersBetweenWritingAndLoan
