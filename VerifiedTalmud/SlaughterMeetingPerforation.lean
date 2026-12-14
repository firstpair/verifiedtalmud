import VerifiedTalmud.Catalog
/-! 19b:10–11. The flags say whether an Israelite performed the first and the last part. Each comparison lacks one of them. Rava’s test asks only whether the Israelite did the cutting. The position of the perforation is an unused input. -/
namespace Talmud.SlaughterMeetingPerforation
open Catalog

def paragraph10 : List String := ["א\"ל", "שחט", "במקום", "נקב", "נעשה", "כמי", "ששחט", "עובד", "כוכבים", "וגמר", "ישראל", "שחט", "ופגע", "בו", "נקב", "נעשה", "כמי", "ששחט", "ישראל", "וגמר", "עובד", "כוכבים", "קרי", "עליה", "עובד", "כוכבים", "עובד", "כוכבים"]
def paragraph11 : List String := ["אמר", "רבא", "שפיר", "קרי", "עליה", "עובד", "כוכבים", "עובד", "כוכבים", "בשלמא", "התם", "מדהוה", "ליה", "לישראל", "למשחט", "רובא", "ולא", "שחט", "כי", "נפקא", "חיותא", "בידא", "דעובד", "כוכבים", "קא", "נפקא", "אלא", "הכא", "מכדי", "משחט", "שחיט", "מה", "לי", "במקום", "נקב", "מה", "לי", "פגע", "בו", "נקב:"]

def words : List String := paragraph10 ++ paragraph11
abbrev fit (israeliteFirst israeliteLast : Bool) := israeliteFirst && israeliteLast
abbrev ravaFit (cutByIsraelite : Bool) := cutByIsraelite

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 29).take 1 = ["רבא"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["כמי", "ששחט", "עובד", "כוכבים", "וגמר", "ישראל"] ∧
     (words.drop 16).take 6 = ["כמי", "ששחט", "ישראל", "וגמר", "עובד", "כוכבים"]) ∧
    (fit false l = false ∧ fit f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 56).take 12 = ["מכדי", "משחט", "שחיט", "מה", "לי", "במקום", "נקב", "מה", "לי", "פגע", "בו", "נקב:"]) ∧
    (ravaFit c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlaughterMeetingPerforation
