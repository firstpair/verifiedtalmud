import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2a:3. The flags record that another offering was slaughtered as a Paschal offering or as a sin offering. Each of the two is enough to disqualify. -/
namespace Talmud.PesachOrSinOfferingIntent
open Catalog

def words : List String := ["יוסי", "בן", "חוני", "אומר", "הנשחטין", "לשם", "פסח", "ולשם", "חטאת", "פסולין"]

abbrev disqualified (asPesach asSinOffering : Bool) := asPesach || asSinOffering

def inPassage (p : Person) : Bool :=
  if p = «yose-b-honi» then decide ((words.drop 0).take 3 = ["יוסי", "בן", "חוני"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «yose-b-honi» = true ∧
     (words.drop 4).take 6 = ["הנשחטין", "לשם", "פסח", "ולשם", "חטאת", "פסולין"]) ∧
    (disqualified p s = false ↔ p = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    (inPassage «yose-b-honi» = true ∧
     (words.drop 0).take 4 = ["יוסי", "בן", "חוני", "אומר"]) ∧
    (disqualified true false = true ∧ disqualified false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PesachOrSinOfferingIntent
