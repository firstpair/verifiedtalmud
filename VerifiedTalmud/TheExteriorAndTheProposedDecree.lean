import VerifiedTalmud.Catalog
/-! 60b:6. The aligned explanation continues Rabbi Hanina’s report at 60b:5 about Rabbi Nehemya. Hold the other stain conditions fixed for an earthenware vessel. The answer rejects an extra decree for the exterior based on the interior. -/
namespace Talmud.TheExteriorAndTheProposedDecree
open Catalog

def words : List String := ["מהו", "דתימא", "ליגזור", "גבו", "אטו", "תוכו", "קמ\"ל"]

abbrev affected1531 (extend interior : Bool) := interior || extend
def inPassage (p : Person) : Bool := [«rabbi-chanina-b-chama»].contains p

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 6 = ["מהו", "דתימא", "ליגזור", "גבו", "אטו", "תוכו"]) ∧
    (affected1531 true i ≠ affected1531 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 5 = ["ליגזור", "גבו", "אטו", "תוכו", "קמ\"ל"]) ∧
    (affected1531 d true ≠ affected1531 d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheExteriorAndTheProposedDecree
