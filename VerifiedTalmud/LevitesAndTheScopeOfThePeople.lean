import VerifiedTalmud.Catalog
/-! 131b:15–17. Use distinct Israelite and Levite categories and keep the two exempt cases outside both. Rav’s proposed response invokes a separate textual inclusion. The two domains have different grounds for inclusion. -/
namespace Talmud.LevitesAndTheScopeOfThePeople
open Catalog

def paragraph15 : List String := ["אבל", "ללוי", "מאי", "פטור", "אי", "הכי", "ליתני", "השוחט", "ללוי", "ולעובד", "כוכבים", "פטור", "מן", "המתנות", "ועוד", "הא", "תניא", "השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות", "ללוי", "ולישראל", "חייב", "תיובתא", "דרב"]
def paragraph16 : List String := ["אמר", "לך", "רב", "תנאי", "היא", "דתניא", "(ויקרא", "טז,", "לג)", "וכפר", "את", "מקדש", "הקדש", "זה", "לפני", "ולפנים"]
def paragraph17 : List String := ["אהל", "מועד", "זה", "היכל", "מזבח", "כמשמעו", "יכפר", "אלו", "עזרות", "כהנים", "כמשמעו", "עם", "הקהל", "אלו", "ישראל", "יכפר", "אלו", "הלוים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev giftsDue (isIsraelite isLevite includesLevites : Bool) := isIsraelite || (isLevite && includesLevites)
abbrev atonement (inPeople separate : Bool) := inPeople || separate

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 28).take 1 = ["דרב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 12 = ["השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות", "ללוי", "ולישראל", "חייב", "תיובתא", "דרב"]) ∧
    (giftsDue true false l = true ∧ giftsDue false true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 29).take 5 = ["אמר", "לך", "רב", "תנאי", "היא"] ∧
     (words.drop 56).take 7 = ["עם", "הקהל", "אלו", "ישראל", "יכפר", "אלו", "הלוים"]) ∧
    (atonement l true = true ∧ giftsDue false true l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LevitesAndTheScopeOfThePeople
