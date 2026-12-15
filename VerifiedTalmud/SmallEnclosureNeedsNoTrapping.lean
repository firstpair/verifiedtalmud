import VerifiedTalmud.Catalog
/-! 24a:8. The mishna that permits it speaks of a small enclosure, where the animal needs no further trapping. The first flag marks an enclosed animal, the second a small enclosure. The Tosefta that forbids it speaks of a large enclosure, where the animal can still evade capture. -/
namespace Talmud.SmallEnclosureNeedsNoTrapping
open Catalog

def words : List String := ["השתא", "דאתית", "להכי", "חיה", "אחיה", "נמי", "לא", "קשיא", "הא", "בביבר", "קטן", "הא", "בביבר", "גדול"]

abbrev mayTake (enclosed small : Bool) : Bool := enclosed && small

theorem textualCase  :
    ((words.drop 8).take 3 = ["הא", "בביבר", "קטן"]) ∧
    (mayTake true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 11).take 3 = ["הא", "בביבר", "גדול"]) ∧
    (mayTake true false = false ∧ mayTake false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SmallEnclosureNeedsNoTrapping
