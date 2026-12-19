import VerifiedTalmud.Catalog
/-! 22b:1. No sacrilege. None in vows. -/
namespace Talmud.NoSacrilegeInKonamot
open Catalog

def words : List String := ["וחכמים", "אומרים", "בין", "הוא", "ובין", "חבירו", "לא", "מעל", "לפי", "שאין", "מעילה", "בקונמות"]

abbrev sacrilege4229 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 8 = ["וחכמים", "אומרים", "בין", "הוא", "ובין", "חבירו", "לא", "מעל"]) ∧
    (sacrilege4229 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["לפי", "שאין", "מעילה", "בקונמות"]) ∧
    (sacrilege4229 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSacrilegeInKonamot
