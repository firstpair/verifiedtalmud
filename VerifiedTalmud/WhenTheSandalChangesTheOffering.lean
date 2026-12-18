import VerifiedTalmud.Catalog
/-! 26a:3. Formalize the question about the obligation to bring any offering. Each input means that the respective birth independently qualifies. The question assumes that the other twin already obligates the mother. The following answer tests this assumption by distinguishing routes of delivery. -/
namespace Talmud.WhenTheSandalChangesTheOffering
open Catalog

def words : List String := ["סנדל", "דתנן", "גבי", "כריתות", "למאי", "הלכתא"]

abbrev due1583 (twin sandal : Bool) := twin || sandal

theorem textualCase (t s : Bool) :
    ((words.drop 0).take 6 = ["סנדל", "דתנן", "גבי", "כריתות", "למאי", "הלכתא"]) ∧
    (due1583 t s ≠ t ↔ t = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 4).take 2 = ["למאי", "הלכתא"]) ∧
    ((∀ s : Bool, due1583 t s = t) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhenTheSandalChangesTheOffering
