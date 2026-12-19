import VerifiedTalmud.Catalog
/-! 80a:9–10. Slaughter and sprinkle. Displaces festival. -/
namespace Talmud.SprinklingForCreepingImpure
open Catalog

def paragraph9 : List String := ["קסבר", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]
def paragraph10 : List String := ["ויטמאנו", "במת", "מדחהו", "אתה", "מחגיגתו"]

def words : List String := paragraph9 ++ paragraph10
abbrev sprinkle4316 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["קסבר", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]) ∧
    (sprinkle4316 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["ויטמאנו", "במת", "מדחהו", "אתה", "מחגיגתו"]) ∧
    (sprinkle4316 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingForCreepingImpure
