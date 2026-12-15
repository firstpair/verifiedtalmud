import VerifiedTalmud.Catalog
/-! 7b:5–7. The flags mark the impurities of idolatry, of forbidden relations and of bloodshed. The flag marks idolatry. Of it the verse says “to defile My sanctuary”, so it counts among the impurities. -/
namespace Talmud.GoatAtonesForThreeImpurities
open Catalog

def paragraph5 : List String := ["יש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "שעיר", "הנעשה", "בפנים", "וכו':", "ת\"ר", "(ויקרא", "טז,", "טז)", "וכפר", "על", "הקדש", "מטומאות", "בני", "ישראל", "וגו'"]
def paragraph6 : List String := ["יש", "לי", "בענין", "זה", "להביא", "שלש", "טומאות", "טומאת", "ע\"ז", "וטומאת", "גילוי", "עריות", "וטומאת", "שפיכות", "דמים"]
def paragraph7 : List String := ["בע\"ז", "הוא", "אומר", "(ויקרא", "כ,", "ג)", "למען", "טמא", "את", "מקדשי", "בגילוי", "עריות", "הוא", "אומר", "(ויקרא", "יח,", "ל)", "ושמרתם", "את", "משמרתי", "לבלתי", "עשות", "מחקות", "התועבות", "וגו'", "ולא", "תטמאו", "בהם", "בשפיכות", "דמים", "הוא", "אומר", "(במדבר", "לה,", "לד)", "ולא", "תטמא", "את", "הארץ", "יכול", "על", "ג'", "טומאות", "הללו", "יהא", "שעיר", "מכפר", "ת\"ל", "(ויקרא", "טז,", "טז)", "מטומאות", "בני", "ישראל", "ולא", "כל", "טומאות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev count (idolatry incest bloodshed : Bool) : Nat := (if idolatry then 1 else 0) + (if incest then 1 else 0) + (if bloodshed then 1 else 0)

theorem textualCase  :
    ((words.drop 23).take 7 = ["יש", "לי", "בענין", "זה", "להביא", "שלש", "טומאות"]) ∧
    (count true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i b : Bool) :
    ((words.drop 38).take 3 = ["בע\"ז", "הוא", "אומר"]) ∧
    (count true i b ≥ 1) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

end Talmud.GoatAtonesForThreeImpurities
