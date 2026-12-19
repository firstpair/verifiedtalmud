import VerifiedTalmud.Catalog
/-! 38a:1. Lowing, excrement, ear flicking. A convulsion. -/
namespace Talmud.ConvulsionSigns
open Catalog

def words : List String := ["גועה", "והטילה", "ריעי", "וכשכשה", "באזנה", "הרי", "זה", "פירכוס", "אמר", "להו", "אצטריכא", "ליה", "לאבא", "לאזוזי", "אוני", "שאני", "אומר", "כל", "שאינו", "דברים", "שהמיתה", "עושה"]

abbrev convulsion3781 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["גועה", "והטילה", "ריעי", "וכשכשה", "באזנה"]) ∧
    (convulsion3781 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["הרי", "זה", "פירכוס"]) ∧
    (convulsion3781 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvulsionSigns
