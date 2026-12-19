import VerifiedTalmud.Catalog
/-! 19b:5. Asked. The flag says whether he acted. -/
namespace Talmud.StoodButDidNotManage
open Catalog

def words : List String := ["אמר", "מר", "עמד", "השני", "לעשות", "מאמר", "ביבמתו", "ולא", "הספיק", "לעשות", "מאמר", "ביבמתו", "עד", "שנולד", "לו", "אח", "ומת", "ראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "או", "חולצת", "או", "מתייבמת", "מאי", "עמד", "ומאי", "לא", "הספיק", "אי", "עבד", "עבד", "ואי", "לא", "עבד", "לא", "עבד"]

abbrev matters4142 (acted : Bool) : Bool := acted

theorem textualCase  :
    ((words.drop 30).take 5 = ["מאי", "עמד", "ומאי", "לא", "הספיק"]) ∧
    (matters4142 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 8 = ["אי", "עבד", "עבד", "ואי", "לא", "עבד", "לא", "עבד"]) ∧
    (matters4142 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoodButDidNotManage
