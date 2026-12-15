import VerifiedTalmud.Catalog
/-! 18a:14–15. Extract the names immediately after the two different relationship markers. Encode only his stated expectation and subsequent inference concerning her sister. No actual miracle or independent proof of conduct is inferred. -/
namespace Talmud.BeruriahAndTheConditionalExpectation
open Catalog

def paragraph14 : List String := ["ברוריא", "דביתהו", "דר'", "מאיר", "ברתיה", "דר'", "חנינא", "בן", "תרדיון", "הואי", "אמרה", "לו", "זילא", "בי", "מלתא", "דיתבא", "אחתאי", "בקובה", "של", "זונות", "שקל", "תרקבא", "דדינרי", "ואזל", "אמר", "אי", "לא", "איתעביד", "בה", "איסורא", "מיתעביד", "ניסא", "אי", "עבדה", "איסורא", "לא", "איתעביד", "לה", "ניסא"]
def paragraph15 : List String := ["אזל", "נקט", "נפשיה", "כחד", "פרשא", "אמר", "לה", "השמיעני", "לי", "אמרה", "ליה", "דשתנא", "אנא", "אמר", "לה", "מתרחנא", "מרתח", "אמרה", "לו", "נפישין", "טובא", "(ואיכא", "טובא", "הכא)", "דשפירן", "מינאי", "אמר", "ש\"מ", "לא", "עבדה", "איסורא", "כל", "דאתי", "אמרה", "ליה", "הכי"]

def words : List String := paragraph14 ++ paragraph15
abbrev expects72 (offense : Bool) := !offense

def inPassage (p : Person) : Bool :=
  if p = «beruriah» then decide ((words.drop 0).take 1 = ["ברוריא"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 6).take 3 = ["חנינא", "בן", "תרדיון"]) else
  false

theorem textualCase  :
    (inPassage «beruriah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 0).take 10 = ["ברוריא", "דביתהו", "דר'", "מאיר", "ברתיה", "דר'", "חנינא", "בן", "תרדיון", "הואי"]) ∧
    ((paragraph14.drop 3).head? = some "מאיר" ∧ (paragraph14.drop 6).take 3 = ["חנינא","בן","תרדיון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «beruriah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 25).take 7 = ["אי", "לא", "איתעביד", "בה", "איסורא", "מיתעביד", "ניסא"] ∧
     (words.drop 32).take 7 = ["אי", "עבדה", "איסורא", "לא", "איתעביד", "לה", "ניסא"] ∧
     (words.drop 66).take 4 = ["ש\"מ", "לא", "עבדה", "איסורא"]) ∧
    ((expects72 o = true ↔ o = false) ∧ expects72 false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BeruriahAndTheConditionalExpectation
