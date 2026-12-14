import VerifiedTalmud.Catalog
/-! 40a:8–10. The first three and the last three. The first flag marks a bed, bench or chair; the second the ground. He sits on the ground because the Divine Presence rests above the bed. -/
namespace Talmud.VisitingTheSickOnTheGround
open Catalog

def paragraph8 : List String := ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "לא", "ליסעוד", "איניש", "קצירא", "לא", "בתלת", "שעי", "קדמייתא", "ולא", "בתלת", "שעי", "בתרייתא", "דיומא", "כי", "היכי", "דלא", "ליסח", "דעתיה", "מן", "רחמי", "תלת", "שעי", "קדמייתא", "רווחא", "דעתיה", "בתרייתא", "תקיף", "חולשיה"]
def paragraph9 : List String := ["אמר", "רבין", "אמר", "רב", "מניין", "שהקב\"ה", "זן", "את", "החולה", "שנאמר", "(תהלים", "מא,", "ד)", "יי'", "יסעדנו", "על", "ערש", "דוי", "וגו'", "ואמר", "רבין", "אמר", "רב", "מניין", "שהשכינה", "שרויה", "למעלה", "ממטתו", "של", "חולה", "שנאמר", "יי'", "יסעדנו", "על", "ערש", "דוי"]
def paragraph10 : List String := ["תניא", "נמי", "הכי", "הנכנס", "לבקר", "את", "החולה", "לא", "ישב", "לא", "על", "גבי", "מטה", "ולא", "ע\"ג", "ספסל", "ולא", "על", "גבי", "כסא", "אלא", "מתעטף", "ויושב", "ע\"ג", "קרקע", "מפני", "שהשכינה", "שרויה", "למעלה", "ממטתו", "של", "חולה", "שנאמר", "יי'", "יסעדנו", "על", "ערש", "דוי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev properSeat (raisedSeat onGround : Bool) := onGround && !raisedSeat

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 2).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «ravin» then decide ((words.drop 34).take 4 = ["אמר", "רבין", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 56).take 3 = ["רב", "מניין", "שהשכינה"]) else
  false

theorem textualCase (first last : Nat) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 9 = ["לא", "בתלת", "שעי", "קדמייתא", "ולא", "בתלת", "שעי", "בתרייתא", "דיומא"]) ∧
    (first = 3 → last = 3 → first + last = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r g : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 90).take 3 = ["אלא", "מתעטף", "ויושב"]) ∧
    (properSeat r g = true ↔ g = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.VisitingTheSickOnTheGround
