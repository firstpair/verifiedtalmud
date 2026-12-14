import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:14–15. The flags mark an appointment of the agent and an appointment still in force. Rav rejects the case on both branches. A true flag marks a vow made on the consent of the public, as distinct from one merely made in public. -/
namespace Talmud.BetrothalAgentAndPublicVow
open Catalog

def paragraph14 : List String := ["אי", "דקטלה", "קם", "ליה", "בדרבה", "מיניה", "אמר", "רב", "שימי", "מחוזנאה", "כגון", "שקיבל", "לה", "קידושין", "מאחר", "אמר", "רב", "אי", "שוויתיה", "שליח", "איהי", "קא", "מבטלא", "ליה", "אי", "לא", "שוויתיה", "שליח", "כל", "כמיניה", "ולא", "כלום", "היא"]
def paragraph15 : List String := ["אלא", "אמר", "רב", "שימי", "מנהרדעא", "כגון", "שהדירה", "ברבים", "הניחא", "למ\"ד", "נדר", "שהודר", "ברבים", "אין", "לו", "הפרה", "אלא", "למ\"ד", "יש", "לו", "הפרה", "מאי", "איכא", "למימר", "דמדירה", "לה", "על", "דעת", "רבים", "דאמר", "אמימר", "הלכתא", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"]

def words : List String := paragraph14 ++ paragraph15
abbrev binding (appointed standing : Bool) := appointed && standing
abbrev annullable (onPublicConsent : Bool) := !onPublicConsent

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-of-mehoza» then decide ((words.drop 8).take 2 = ["שימי", "מחוזנאה"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["אמר", "רב", "אי"]) else
  if p = «amemar» then decide ((words.drop 62).take 2 = ["דאמר", "אמימר"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rav-shimi-of-mehoza» = true ∧
     inPassage «rav» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 17).take 7 = ["אי", "שוויתיה", "שליח", "איהי", "קא", "מבטלא", "ליה"] ∧
     (words.drop 24).take 6 = ["אי", "לא", "שוויתיה", "שליח", "כל", "כמיניה"]) ∧
    (binding false s = false ∧ binding a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-shimi-of-mehoza» = true ∧
     inPassage «rav» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 65).take 12 = ["נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"]) ∧
    (annullable c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BetrothalAgentAndPublicVow
