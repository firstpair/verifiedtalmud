import VerifiedTalmud.Catalog
/-! 169b:3–6. Let zero mean before dispossession and one mean later, after produce may already be taken. Without an initial inquiry, warranty gives a reason to return to the seller. Its absence can preclude discovery altogether. In the reply, possible repayment in money prompts an inquiry before collection. A claim to land does not prompt the same inquiry. Compare the resulting timing even when warranty is available. -/
namespace Talmud.ReceiptAndDelayedDiscovery
open Catalog

def paragraph3 : List String := ["אדהכי", "והכי", "שמיט", "ואכיל", "פירי"]
def paragraph4 : List String := ["אי", "נמי", "ללוקח", "שלא", "באחריות"]
def paragraph5 : List String := ["אי", "הכי", "שטרי", "הלואה", "נמי"]
def paragraph6 : List String := ["התם", "דזוזי", "מסיק", "אמרי", "פייסיה", "בעל", "חוב", "בזוזי", "הכא", "דארעא", "מסיק", "מידע", "ידעי", "דמאן", "דמסיק", "ארעא", "בזוזי", "לא", "מפייס"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context169bp1 : List String := ["אמר", "להו", "בעלמא", "כותבין", "שובר", "והכא", "היינו", "טעמא", "דדלמא", "אזיל", "בעל", "חוב", "וטריף", "מיניה", "דלוקח", "ואזיל", "איהו", "וטריף", "לקוחות", "ושובר", "גבי", "לקוחות", "ליכא"]
def discover (asksFirst warranty : Bool) : Option Nat :=
  if asksFirst then some 0 else if warranty then some 1 else none
def asks (moneyDebt : Bool) := moneyDebt

theorem textualCase (w : Bool) :
    ((words.drop 0).take 5 = ["אדהכי", "והכי", "שמיט", "ואכיל", "פירי"] ∧
     (words.drop 5).take 5 = ["אי", "נמי", "ללוקח", "שלא", "באחריות"]) ∧
    ((context169bp1.drop 19).take 4 = ["ושובר", "גבי", "לקוחות", "ליכא"] ∧ ((discover false w = some 1 ↔ w = true) ∧ (discover false w = none ↔ w = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 10).take 5 = ["אי", "הכי", "שטרי", "הלואה", "נמי"] ∧
     (words.drop 19).take 4 = ["פייסיה", "בעל", "חוב", "בזוזי"] ∧
     (words.drop 28).take 6 = ["דמאן", "דמסיק", "ארעא", "בזוזי", "לא", "מפייס"]) ∧
    ((context169bp1.drop 19).take 4 = ["ושובר", "גבי", "לקוחות", "ליכא"] ∧ (discover (asks true) w = some 0 ∧ discover (asks false) w ≠ some 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReceiptAndDelayedDiscovery
