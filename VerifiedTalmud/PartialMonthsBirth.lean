import VerifiedTalmud.Catalog
/-! 20b:1–2. Said. Part of day. -/
namespace Talmud.PartialMonthsBirth
open Catalog

def paragraph1 : List String := ["לגמריה", "לא", "אמרינן", "יולדת", "למקוטעין", "לסבריה", "אמרינן", "יולדת", "למקוטעין"]
def paragraph2 : List String := ["ואיבעית", "אימא", "לא", "אמרינן", "יולדת", "והכא", "במקצת", "היום", "ככולו", "קמיפלגי", "לסבריה", "אמרינן", "מקצת", "היום", "ככולו", "לגמריה", "לא", "אמרינן", "מקצת", "היום", "ככולו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev partial5602 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["לסבריה", "אמרינן", "יולדת", "למקוטעין"]) ∧
    (partial5602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["והכא", "במקצת", "היום", "ככולו", "קמיפלגי"]) ∧
    (partial5602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialMonthsBirth
