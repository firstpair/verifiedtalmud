import VerifiedTalmud.Catalog
/-! 54b:19. The flags say whether an animal and whether young. Young like old. -/
namespace Talmud.YoungAnimalLikeOld
open Catalog

def words : List String := ["תנו", "רבנן", "זכור", "לא", "עשו", "בו", "קטן", "כגדול", "בהמה", "עשו", "בה", "קטנה", "כגדולה"]

abbrev liable3450 (animal young : Bool) : Bool := animal || !young

theorem textualCase  :
    ((words.drop 2).take 6 = ["זכור", "לא", "עשו", "בו", "קטן", "כגדול"]) ∧
    (liable3450 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["בהמה", "עשו", "בה", "קטנה", "כגדולה"]) ∧
    (liable3450 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoungAnimalLikeOld
