import VerifiedTalmud.Catalog
/-! 56b:7–8. The five flags are the five criteria. Vegetables. -/
namespace Talmud.CornerFromVegetables
open Catalog

def paragraph7 : List String := ["ונותנין", "פיאה", "לירק:", "ולית", "להו", "לאנשי", "יריחו", "הא", "דתנן", "כלל", "אמרו", "בפיאה", "כל", "שהוא", "אוכל", "ונשמר", "וגידולו", "מן", "הארץ", "ולקיטתו", "כאחת", "ומכניסו", "לקיום", "חייב", "בפיאה"]
def paragraph8 : List String := ["כל", "שהוא", "אוכל", "פרט", "לספיחי", "סטיס", "וקוצה", "ונשמר", "פרט", "להפקר", "וגידולו", "מן", "הארץ", "פרט", "לכמהין", "ופטריות", "ולקיטתן", "כאחת", "פרט", "לתאנים", "ומכניסו", "לקיום", "פרט", "לירק"]

def words : List String := paragraph7 ++ paragraph8
abbrev peah2684 (food guarded fromLand together stored : Bool) : Bool := food && guarded && fromLand && together && stored

theorem textualCase  :
    ((words.drop 12).take 13 = ["כל", "שהוא", "אוכל", "ונשמר", "וגידולו", "מן", "הארץ", "ולקיטתו", "כאחת", "ומכניסו", "לקיום", "חייב", "בפיאה"]) ∧
    (peah2684 true true true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 4 = ["ומכניסו", "לקיום", "פרט", "לירק"]) ∧
    (peah2684 true true true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CornerFromVegetables
