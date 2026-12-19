import VerifiedTalmud.Catalog
/-! 56b:13. The text selects the change of clothes in Joseph’s story before the verse about lost strength. This models a prescribed order of recitation. A well calls for living water and a reed for the verse promising it will not break. The three images select distinct openings. -/
namespace Talmud.ThreeFavorableDreamVerses
open Catalog

def words : List String := ["הרואה", "תגלחת", "בחלום", "ישכים", "ויאמר", "(בראשית", "מא,", "יד)", "ויגלח", "ויחלף", "שמלותיו", "קודם", "שיקדמנו", "פסוק", "אחר", "((שופטים", "טז,", "יז)", "כי)", "אם", "גלחתי", "וסר", "ממני", "כחי", "הרואה", "באר", "בחלום", "ישכים", "ויאמר", "(שיר", "השירים", "ד,", "טו)", "באר", "מים", "חיים", "קודם", "שיקדמנו", "פסוק", "אחר", "(ירמיהו", "ו,", "ז)", "כהקיר", "ביר", "מימיה", "הרואה", "קנה", "בחלום", "ישכים", "ויאמר", "(ישעיהו", "מב,", "ג)", "קנה", "רצוץ", "לא", "ישבר", "קודם", "שיקדמנו", "פסוק", "אחר", "(מלכים", "ב", "יח,", "כא)", "הנה", "בטחת", "לך", "על", "משענת", "הקנה", "הרצוץ"]

inductive Dream where
  | shaving | well | reed
  deriving DecidableEq
inductive OpeningVerse where
  | changeOfClothes | livingWater | notBroken
  deriving DecidableEq
def assign : Dream → OpeningVerse
  | .shaving => .changeOfClothes
  | .well => .livingWater
  | .reed => .notBroken

theorem textualCase  :
    ((words.drop 0).take 3 = ["הרואה", "תגלחת", "בחלום"] ∧
     (words.drop 8).take 3 = ["ויגלח", "ויחלף", "שמלותיו"] ∧
     (words.drop 19).take 5 = ["אם", "גלחתי", "וסר", "ממני", "כחי"]) ∧
    (assign .shaving = .changeOfClothes) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Dream) :
    ((words.drop 24).take 3 = ["הרואה", "באר", "בחלום"] ∧
     (words.drop 33).take 3 = ["באר", "מים", "חיים"] ∧
     (words.drop 46).take 3 = ["הרואה", "קנה", "בחלום"] ∧
     (words.drop 54).take 4 = ["קנה", "רצוץ", "לא", "ישבר"]) ∧
    ((assign .well = .livingWater ∧ assign .reed = .notBroken) ∧ (assign x = assign y ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.ThreeFavorableDreamVerses
