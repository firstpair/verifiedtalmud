import VerifiedTalmud.Catalog
/-! 15b:7–8. The flag says whether the edge is serrated. Serrated ones that strangle. -/
namespace Talmud.SmoothSideOfTheSickle
open Catalog

def paragraph7 : List String := ["מתני׳", "השוחט", "במגל", "יד", "בצור", "ובקנה", "שחיטתו", "כשרה"]
def paragraph8 : List String := ["הכל", "שוחטין", "ולעולם", "שוחטין", "ובכל", "שוחטין", "חוץ", "ממגל", "קציר", "והמגירה", "והשינים", "והציפורן", "מפני", "שהם", "חונקין:"]

def words : List String := paragraph7 ++ paragraph8
abbrev valid2626 (serrated : Bool) : Bool := !serrated

theorem textualCase  :
    ((words.drop 1).take 7 = ["השוחט", "במגל", "יד", "בצור", "ובקנה", "שחיטתו", "כשרה"]) ∧
    (valid2626 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 9 = ["חוץ", "ממגל", "קציר", "והמגירה", "והשינים", "והציפורן", "מפני", "שהם", "חונקין:"]) ∧
    (valid2626 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmoothSideOfTheSickle
