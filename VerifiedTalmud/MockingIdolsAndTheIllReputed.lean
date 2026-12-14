import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:18. Target 1 is an idol, which may be mocked whatever the flag; target 2 is a person. Only one whose reputation is bad; one of good name may be praised instead. -/
namespace Talmud.MockingIdolsAndTheIllReputed
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "אחא", "בריה", "דרב", "איקא", "שרי", "ליה", "לבר", "ישראל", "למימר", "ליה", "לעובד", "כוכבים", "שקליה", "לעבודת", "כוכבים", "ואנחיה", "בשין", "תיו", "שלו", "אמר", "רב", "אשי", "האי", "מאן", "דסנאי", "שומעניה", "שרי", "ליה", "לבזוייה", "בגימ\"ל", "ושי\"ן", "האי", "מאן", "דשפיר", "שומעניה", "שרי", "לשבוחיה", "ומאן", "דשבחיה", "ינוחו", "לו", "ברכות", "על", "ראשו:"]

abbrev mayDisparage (target : Nat) (badReputation : Bool) := decide (target = 1) || (decide (target = 2) && badReputation)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 6).take 5 = ["דרב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 4 = ["שקליה", "לעבודת", "כוכבים", "ואנחיה"]) ∧
    (mayDisparage 1 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 7 = ["האי", "מאן", "דסנאי", "שומעניה", "שרי", "ליה", "לבזוייה"]) ∧
    (mayDisparage 2 true = true ∧ mayDisparage 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MockingIdolsAndTheIllReputed
