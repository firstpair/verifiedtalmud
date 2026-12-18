import VerifiedTalmud.Catalog
/-! 7a:14–15. The flag says whether Shabbat in general is meant. Shabbat in general beyond Sukkot’s. -/
namespace Talmud.ShabbatBeyondSukkot
open Catalog

def paragraph14 : List String := ["מאי", "לאו", "יתירה", "שבת", "דסוכה", "אסוכה", "ולא", "אמרינן", "מגו"]
def paragraph15 : List String := ["לא", "יתירה", "שבת", "דעלמא", "על", "שבת", "דסוכה"]

def words : List String := paragraph14 ++ paragraph15
abbrev stricter3260 (shabbatInGeneral : Bool) : Bool := shabbatInGeneral

theorem textualCase  :
    ((words.drop 0).take 6 = ["מאי", "לאו", "יתירה", "שבת", "דסוכה", "אסוכה"]) ∧
    (stricter3260 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["לא", "יתירה", "שבת", "דעלמא", "על", "שבת", "דסוכה"]) ∧
    (stricter3260 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatBeyondSukkot
