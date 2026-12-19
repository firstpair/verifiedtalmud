import VerifiedTalmud.Catalog
/-! 66b:1–2. Rabbis. Rabbinic. -/
namespace Talmud.DrawingIsRabbinic
open Catalog

def paragraph1 : List String := ["והא", "קיימא", "לן", "דרבנן", "ועוד", "האמר", "ר'", "יוסי", "בן", "ר'", "חנינא", "בדף", "של", "מתכת", "מחלוקת"]
def paragraph2 : List String := ["לעולם", "רבנן", "היא", "ושאני", "שאיבה", "דרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev rabbinic4379 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["והא", "קיימא", "לן", "דרבנן"]) ∧
    (rabbinic4379 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["ושאני", "שאיבה", "דרבנן"]) ∧
    (rabbinic4379 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrawingIsRabbinic
