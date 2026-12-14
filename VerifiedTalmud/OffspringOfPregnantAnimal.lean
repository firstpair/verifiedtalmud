import VerifiedTalmud.Catalog
/-! 30b:25. A true flag means conception preceded the act. Rava says that both mother and offspring were involved. The model applies this only when the offspring already existed. -/
namespace Talmud.OffspringOfPregnantAnimal
open Catalog

def words : List String := ["אבל", "עיברו", "ולבסוף", "נרבעו", "דברי", "הכל", "אסורין", "ורבא", "לטעמיה", "דאמר", "רבא", "ולד", "נרבעת", "אסורה", "היא", "וולדה", "נרבעו", "ולד", "נוגחת", "אסור", "היא", "וולדה", "נגחו"]

abbrev offspringForbidden (pregnantAtAct : Bool) := pregnantAtAct

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["עיברו", "ולבסוף", "נרבעו", "דברי", "הכל", "אסורין"]) ∧
    (offspringForbidden true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["היא", "וולדה", "נרבעו"]) ∧
    (offspringForbidden a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OffspringOfPregnantAnimal
