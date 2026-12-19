import VerifiedTalmud.Catalog
/-! 43a:2. Not yet existing. Ox and slave exist. -/
namespace Talmud.OxAndSlaveExist
open Catalog

def words : List String := ["ותבעי", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "אלא", "כגון", "פירות", "דקל", "דהשתא", "מיהא", "ליתנהו", "אבל", "הכא", "הא", "קאי", "שור", "והא", "קאי", "עבד", "מאי"]

abbrev exists4935 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 7 = ["אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (exists4935 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["הא", "קאי", "שור", "והא", "קאי", "עבד"]) ∧
    (exists4935 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxAndSlaveExist
