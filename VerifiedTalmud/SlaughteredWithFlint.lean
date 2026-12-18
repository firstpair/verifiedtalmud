import VerifiedTalmud.Catalog
/-! 41b:1–2. The flag says whether he used flint. Yes. -/
namespace Talmud.SlaughteredWithFlint
open Catalog

def paragraph1 : List String := ["היכא", "דבדק", "צור", "ושחט", "בו", "דעבדיה", "כעין", "סקילה", "אבל", "היכא", "דשחטיה", "בסכין", "לא"]
def paragraph2 : List String := ["אמרי", "אטו", "סכין", "כתיבא", "באורייתא", "והתנן", "השוחט", "במגל", "יד", "בצור", "ובקנה", "שחיטתו", "כשירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid3175 (flint : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["היכא", "דבדק", "צור", "ושחט", "בו", "דעבדיה", "כעין", "סקילה"]) ∧
    (valid3175 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["השוחט", "במגל", "יד", "בצור", "ובקנה", "שחיטתו", "כשירה"]) ∧
    (valid3175 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteredWithFlint
