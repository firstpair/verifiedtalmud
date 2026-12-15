import VerifiedTalmud.Catalog
/-! 65a:9–11. Input 0 is the minor daughter he claims, 1 the adult daughter who claims him. He is forbidden to the minor’s relatives on his own word, and permitted to the adult’s relatives. The first flag marks a person’s own claim, the second that the other side is certain of her words. One might think her certainty binds him, but the mishna teaches that each is bound only by his or her own claim. -/
namespace Talmud.WhoseWordForbidsTheRelatives
open Catalog

def paragraph9 : List String := ["קדשתי", "את", "בתך", "והיא", "אומרת", "לא", "קדשת", "אלא", "אותי", "הוא", "אסור", "בקרובות", "קטנה", "וקטנה", "מותרת", "בקרוביו", "הוא", "מותר", "בקרובות", "גדולה", "וגדולה", "אסורה", "בקרוביו"]
def paragraph10 : List String := ["גמ׳", "האומר", "לאשה", "קדשתיך", "וכו'", "וצריכא", "דאי", "אשמעינן", "גביה", "דידיה", "משום", "דגברא", "לא", "איכפת", "ליה", "ומיקרי", "אמר"]
def paragraph11 : List String := ["אבל", "איהי", "אימא", "אי", "לאו", "דקים", "לה", "בדיבורה", "לא", "הות", "אמרה", "וליתסר", "איהו", "בקרובותיה", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev heBound (daughter : Nat) : Bool := daughter == 0
abbrev boundBy (ownClaim certainOther : Bool) : Bool := ownClaim || (certainOther && false)

theorem textualCase  :
    ((words.drop 9).take 4 = ["הוא", "אסור", "בקרובות", "קטנה"]) ∧
    (heBound 0 = true ∧ heBound 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 40).take 11 = ["אבל", "איהי", "אימא", "אי", "לאו", "דקים", "לה", "בדיבורה", "לא", "הות", "אמרה"]) ∧
    (boundBy false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhoseWordForbidsTheRelatives
