import VerifiedTalmud.Catalog
/-! 61a:7. Not sold. Not sold. -/
namespace Talmud.InnerRoomNotSold
open Catalog

def words : List String := ["ולא", "את", "החדר", "שלפנים", "הימנו:", "השתא", "יציע", "לא", "מיזדבן", "חדר", "מיבעיא"]

abbrev sold4492 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולא", "את", "החדר", "שלפנים", "הימנו:"]) ∧
    (sold4492 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["השתא", "יציע", "לא", "מיזדבן", "חדר", "מיבעיא"]) ∧
    (sold4492 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerRoomNotSold
