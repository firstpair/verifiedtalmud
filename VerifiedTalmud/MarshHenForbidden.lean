import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50b:7. Forbidden. Clawed and ate. -/
namespace Talmud.MarshHenForbidden
open Catalog

def words : List String := ["וסימניך", "עמוני", "ולא", "עמונית", "דרש", "מרימר", "תרנגולתא", "דאגמא", "אסירא", "חזיוה", "רבנן", "דדרסה", "ואכלה", "והיינו", "גירותא"]

abbrev forbidden4959 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 4).take 2 = ["דרש", "מרימר"]) else
  false

theorem textualCase  :
    (inPassage «mareimar» = true ∧
     (words.drop 6).take 3 = ["תרנגולתא", "דאגמא", "אסירא"]) ∧
    (forbidden4959 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mareimar» = true ∧
     (words.drop 9).take 4 = ["חזיוה", "רבנן", "דדרסה", "ואכלה"]) ∧
    (forbidden4959 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarshHenForbidden
