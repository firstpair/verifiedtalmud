import VerifiedTalmud.Catalog
/-! 28b:11. In the narrative, Shmuel taught the next day. There is no intervening whole day between the incident and the public teaching. Number the days of the week from zero with Shabbat last. The teaching concerns Shabbat but its reported delivery falls on the first day of the next week. -/
namespace Talmud.TheSequenceOfShmuelsEyeRuling
open Catalog

def words : List String := ["וכי", "מדידי", "הוא", "דמר", "שמואל", "היא", "ההיא", "אמתא", "דהואי", "בי", "מר", "שמואל", "דקדחא", "לה", "עינא", "בשבתא", "צווחא", "וליכא", "דאשגח", "בה", "פקעא", "עינא", "למחר", "נפק", "מר", "שמואל", "ודרש", "עין", "שמרדה", "מותר", "לכוחלה", "בשבת", "מאי", "טעמא", "דשורייני", "דעינא", "באובנתא", "דליבא", "תלו"]

def nextDay (before afterDay : Nat) := afterDay = before + 1

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (incident teaching d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 11 = ["צווחא", "וליכא", "דאשגח", "בה", "פקעא", "עינא", "למחר", "נפק", "מר", "שמואל", "ודרש"]) ∧
    (nextDay incident teaching → ¬ (incident < d ∧ d < teaching)) := by
  refine ⟨by decide, ?_⟩
  unfold nextDay
  omega

theorem consequence (incident teaching : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 1 = ["בשבתא"] ∧
     (words.drop 22).take 10 = ["למחר", "נפק", "מר", "שמואל", "ודרש", "עין", "שמרדה", "מותר", "לכוחלה", "בשבת"]) ∧
    (incident % 7 = 6 → nextDay incident teaching → teaching % 7 = 0 ∧ teaching / 7 = incident / 7 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold nextDay
  omega

end Talmud.TheSequenceOfShmuelsEyeRuling
