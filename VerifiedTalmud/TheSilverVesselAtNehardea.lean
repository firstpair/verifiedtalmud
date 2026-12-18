import VerifiedTalmud.Catalog
/-! 14a:19. Rabbi Ahai owns the vessel in Nehardea. Track custody separately from title using the collection and request for return in 14b:1. Assume only the two stated ways to end transit. Assume the agents collected the vessel. Returning it to the holders also ends transit, without delivery to its owner. No liability finding follows from custody alone. -/
namespace Talmud.TheSilverVesselAtNehardea
open Catalog

def words : List String := ["ר'", "אחי", "בר'", "יאשיה", "הוה", "ליה", "איספקא", "דכספא", "בנהרדעא"]

abbrev away2138 (collected returned delivered : Bool) := collected && !returned && !delivered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 0).take 4 = ["ר'", "אחי", "בר'", "יאשיה"]) else
  false

theorem textualCase (c r d : Bool) :
    (inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 0).take 9 = ["ר'", "אחי", "בר'", "יאשיה", "הוה", "ליה", "איספקא", "דכספא", "בנהרדעא"]) ∧
    (away2138 c r d = true ↔ c = true ∧ r = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> cases d <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 4).take 5 = ["הוה", "ליה", "איספקא", "דכספא", "בנהרדעא"]) ∧
    ((away2138 true r d = false ∧ d = false) ↔ r = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.TheSilverVesselAtNehardea
