import VerifiedTalmud.Catalog
/-! 47b:3–4. Asked. No. -/
namespace Talmud.StringentNotLenient
open Catalog

def paragraph3 : List String := ["מאי"]
def paragraph4 : List String := ["מדזריקת", "פיגול", "קבעה", "ללחם", "בפיגול", "ביוצא", "כבשר", "זריקה", "שלא", "לשמה", "נמי", "שריא", "ליה", "ללחם", "או", "דלמא", "לחומרא", "אמרינן", "לקולא", "לא", "אמרי'"]

def words : List String := paragraph3 ++ paragraph4
abbrev lenient4396 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאי"]) ∧
    (lenient4396 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["לחומרא", "אמרינן", "לקולא", "לא", "אמרי'"]) ∧
    (lenient4396 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringentNotLenient
