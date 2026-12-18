import VerifiedTalmud.Catalog
/-! 20a:1. The flags say whether one follows Rabbi Eliezer and whether made for lying. Unspecified are fit. -/
namespace Talmud.MatForLyingOrRoofing
open Catalog

def words : List String := ["והכי", "קאמר", "מחצלת", "הקנים", "גדולה", "עשאה", "לשכיבה", "מקבלת", "טומאה", "ואין", "מסככין", "בה", "טעמא", "דעשאה", "לשכיבה", "הא", "סתמא", "נעשה", "כמי", "שעשאה", "לסיכוך", "מסככין", "בה", "(קטנה", "עשאה", "לסיכוך", "מסככין", "בה", "טעמא", "דעשאה", "לסיכוך", "הא", "סתמא", "נעשה", "כמי", "שעשאה", "לשכיבה", "ואין", "מסככין", "בה)", "ואתא", "ר'", "אליעזר", "למימר", "אחת", "קטנה", "ואחת", "גדולה", "סתמא", "כשרה", "לסיכוך"]

abbrev roof3375 (eliezer madeForLying : Bool) : Bool := eliezer || !madeForLying

theorem textualCase  :
    ((words.drop 2).take 10 = ["מחצלת", "הקנים", "גדולה", "עשאה", "לשכיבה", "מקבלת", "טומאה", "ואין", "מסככין", "בה"]) ∧
    (roof3375 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 7 = ["אחת", "קטנה", "ואחת", "גדולה", "סתמא", "כשרה", "לסיכוך"]) ∧
    (roof3375 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatForLyingOrRoofing
