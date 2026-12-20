import VerifiedTalmud.Catalog
/-! 93b:7, 93b:8. Assume all other duties satisfied. The first coordinate tracks atonement through the blood. The second also demands that the ancillary rite receive its due. Apply the same distinction to waving and compare a defect in the blood service with neglect of the accompanying rite. -/
namespace Talmud.AtonementAndNeglectedRites
open Catalog

def paragraph7 : List String := ["סמיכה", "שירי", "מצוה:", "ת\"ר", "(ויקרא", "א,", "ד)", "וסמך", "(ויקרא", "א,", "ד)", "ונרצה", "וכי", "סמיכה", "מכפרת", "והלא", "אין", "כפרה", "אלא", "בדם", "שנאמר", "(ויקרא", "יז,", "יא)", "כי", "הדם", "הוא", "בנפש", "יכפר", "אלא", "לומר", "לך", "שאם", "עשאה", "לסמיכה", "שירי", "מצוה", "מעלה", "עליו", "הכתוב", "כאילו", "לא", "כיפר", "וכיפר"]
def paragraph8 : List String := ["ותניא", "גבי", "תנופה", "כי", "האי", "גוונא", "(ויקרא", "יד,", "כא)", "לתנופה", "לכפר", "וכי", "תנופה", "מכפרת", "והלא", "אין", "כפרה", "אלא", "בדם", "שנאמר", "כי", "הדם", "הוא", "בנפש", "יכפר", "אלא", "לומר", "לך", "שאם", "עשאה", "לתנופה", "שירי", "מצוה", "מעלה", "עליו", "הכתוב", "כאילו", "לא", "כיפר", "וכיפר:"]
def words : List String := paragraph7 ++ paragraph8

def assessment (blood ancillary : Bool) := (blood, blood && ancillary)

theorem leaning (b h : Bool) :
    ((words.drop 12).take 3 = ["וכי", "סמיכה", "מכפרת"] ∧
     (words.drop 40).take 4 = ["כאילו", "לא", "כיפר", "וכיפר"]) ∧
    ((assessment b h).1 ≠ (assessment b h).2 ↔ b = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem waving (w : Bool) :
    ((words.drop 55).take 3 = ["וכי", "תנופה", "מכפרת"] ∧
     (words.drop 58).take 5 = ["והלא", "אין", "כפרה", "אלא", "בדם"]) ∧
    (assessment false w = (false,false) ∧ assessment false w ≠ assessment true false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AtonementAndNeglectedRites
