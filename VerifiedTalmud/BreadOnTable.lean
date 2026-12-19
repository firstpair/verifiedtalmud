import VerifiedTalmud.Catalog
/-! 19b:18–19. Half. Animal. -/
namespace Talmud.BreadOnTable
open Catalog

def paragraph18 : List String := ["ופת", "אורחיה", "הוא", "ורמינהו", "אכלה", "פת", "ובשר", "ותבשיל", "משלם", "חצי", "נזק", "מאי", "לאו", "בבהמה", "לא", "בחיה"]
def paragraph19 : List String := ["חיה", "בשר", "אורחיה", "הוא", "דמטוי", "ואיבעית", "אימא", "בטביא", "ואיבעית", "אימא", "לעולם", "בבהמה", "ובפתורא"]

def words : List String := paragraph18 ++ paragraph19
abbrev half5339 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["אכלה", "פת", "ובשר", "ותבשיל", "משלם", "חצי", "נזק"]) ∧
    (half5339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["ואיבעית", "אימא", "לעולם", "בבהמה", "ובפתורא"]) ∧
    (half5339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadOnTable
