import VerifiedTalmud.Catalog
/-! 16a:4–9. Reputation can persist through one’s children. For a gift, only keeping one’s word supplies the proposed motive, since no purchase money was taken. Redirection and passive inheritance do not show such intent. In debt collection only choosing that parcel over another does. -/
namespace Talmud.RobberReliabilityAndChoice
open Catalog

def paragraph4 : List String := ["סוף", "סוף", "קרו", "לבניה", "בני", "גזלנא"]
def paragraph5 : List String := ["אלא", "איכא", "בינייהו", "דיהבה", "במתנה", "מאן", "דאמר", "ניחא", "ליה", "דליקום", "בהמנותיה", "מתנה", "נמי", "ניחא", "ליה", "דליקום", "בהמנותיה", "מאן", "דאמר", "ניחא", "ליה", "דלא", "נקריוהו", "גזלנא", "א\"ל", "מאי", "גזלינא", "מינך:"]
def paragraph6 : List String := ["פשיטא", "זבנה", "אורתה", "ויהבה", "במתנה", "לאו", "לאוקמה", "קמי", "לוקח", "קא", "בעי"]
def paragraph7 : List String := ["נפלה", "ליה", "בירושה", "ירושה", "ממילא", "היא", "ולאו", "איהו", "קא", "טרח", "אבתרה"]
def paragraph8 : List String := ["גבי", "איהו", "בחובו", "חזינא", "אי", "אית", "ליה", "ארעא", "אחריתי", "ואמר", "האי", "בעינא", "לאוקמה", "קמיה", "לוקח", "קא", "בעי"]
def paragraph9 : List String := ["ואי", "לא", "זוזי", "הוא", "דבעי", "אפרועי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def motive (honorWord gift : Bool) := honorWord || !gift
inductive Acquisition where
  | redirected | inherited | chosenDebt | onlyDebt
  deriving DecidableEq
def evidenceForBuyer : Acquisition → Bool
  | .chosenDebt => true
  | _ => false

theorem textualCase (gift : Bool) :
    ((words.drop 2).take 4 = ["קרו", "לבניה", "בני", "גזלנא"] ∧
     (words.drop 6).take 5 = ["אלא", "איכא", "בינייהו", "דיהבה", "במתנה"] ∧
     (words.drop 17).take 6 = ["מתנה", "נמי", "ניחא", "ליה", "דליקום", "בהמנותיה"]) ∧
    (motive true gift ≠ motive false gift ↔ gift = true) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> decide

theorem consequence (a : Acquisition) :
    ((words.drop 35).take 4 = ["זבנה", "אורתה", "ויהבה", "במתנה"] ∧
     (words.drop 48).take 3 = ["ירושה", "ממילא", "היא"] ∧
     (words.drop 60).take 8 = ["אי", "אית", "ליה", "ארעא", "אחריתי", "ואמר", "האי", "בעינא"] ∧
     (words.drop 73).take 6 = ["ואי", "לא", "זוזי", "הוא", "דבעי", "אפרועי"]) ∧
    (evidenceForBuyer a = true ↔ a = .chosenDebt) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RobberReliabilityAndChoice
