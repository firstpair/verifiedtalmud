import VerifiedTalmud.Catalog
/-! 52b:8–10. The first flag says the property is a gift, a division among brothers or a convert’s estate, the second that the recipient did any such act. Then any act suffices, since no claim need accompany it. The first flag says the act was done in the giver’s presence, the second that the giver told him to go and take possession. In his presence no such words are needed; otherwise they are. -/
namespace Talmud.LockingFencingAndBreachingAsPossession
open Catalog

def paragraph8 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "במה", "דברים", "אמורים", "בחזקה", "שיש", "עמה", "טענה", "כגון", "מוכר", "אומר", "לא", "מכרתי", "ולוקח", "אומר", "לקחתי"]
def paragraph9 : List String := ["אבל", "חזקה", "שאין", "עמה", "טענה", "כגון", "נותן", "מתנה", "והאחין", "שחלקו", "והמחזיק", "בנכסי", "הגר", "דלמקני", "בעלמא", "הוא", "נעל", "גדר", "פרץ", "כל", "שהוא", "הרי", "זו", "חזקה"]
def paragraph10 : List String := ["תני", "רב", "הושעיא", "בקדושין", "דבי", "לוי", "נעל", "גדר", "פרץ", "כל", "שהוא", "בפניו", "הרי", "זו", "חזקה", "בפניו", "אין", "שלא", "בפניו", "לא", "אמר", "רבא", "הכי", "קאמר", "בפניו", "לא", "צריך", "למימר", "ליה", "לך", "חזק", "וקני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev possessionWithoutClaim (giftOrDivision anyAct : Bool) := giftOrDivision && anyAct
abbrev acquiredByAct (inPresence toldToTake : Bool) := inPresence || toldToTake

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 43).take 3 = ["תני", "רב", "הושעיא"]) else
  if p = «rava» then decide ((words.drop 63).take 4 = ["אמר", "רבא", "הכי", "קאמר"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 8 = ["נעל", "גדר", "פרץ", "כל", "שהוא", "הרי", "זו", "חזקה"]) ∧
    (possessionWithoutClaim g a = true ↔ g = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 8 = ["בפניו", "לא", "צריך", "למימר", "ליה", "לך", "חזק", "וקני"]) ∧
    (acquiredByAct p t = true ↔ p = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.LockingFencingAndBreachingAsPossession
