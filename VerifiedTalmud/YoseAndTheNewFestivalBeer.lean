import VerifiedTalmud.Catalog
/-! 12b:8–9. In the case of deliberate use of a new batch, require festival use in either reading. The permission to use this device matters only if old beer is available and the brewer intends to drink the new beer during the festival. Changing just the planned use of the new batch matters only when beer is wanted for the festival, a prior supply exists and the proposed device is accepted. This concerns advance planning, not accidental leftovers. -/
namespace Talmud.YoseAndTheNewFestivalBeer
open Catalog

def paragraph8 : List String := ["מטילין", "שכר", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "ואם", "הטיל", "והותיר", "הרי", "זה", "מותר", "ובלבד", "שלא", "יערים"]
def paragraph9 : List String := ["ורמינהו", "מטילין", "שכר", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "אחד", "שכר", "תמרים", "ואחד", "שכר", "שעורים", "ואע\"פ", "שיש", "לו", "ישן", "מערים", "ושותה", "מן", "החדש", "תנאי", "היא", "דתניא", "אין", "מערימין", "בכך", "ר'", "יוסי", "בר", "יהודה", "אומר", "מערימין"]

def words : List String := paragraph8 ++ paragraph9
def brew (need old drinksNew permitDevice : Bool) := need && (!old || (permitDevice && drinksNew))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 49).take 3 = ["יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (n o d : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 15).take 3 = ["ובלבד", "שלא", "יערים"] ∧
     (words.drop 34).take 8 = ["ואע\"פ", "שיש", "לו", "ישן", "מערים", "ושותה", "מן", "החדש"] ∧
     (words.drop 49).take 5 = ["יוסי", "בר", "יהודה", "אומר", "מערימין"]) ∧
    (brew n o d true ≠ brew n o d false ↔ n = true ∧ o = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases o <;> cases d <;> decide

theorem consequence (n o p : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 6 = ["לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור"] ∧
     (words.drop 39).take 3 = ["ושותה", "מן", "החדש"]) ∧
    (brew n o true p ≠ brew n o false p ↔ n = true ∧ o = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases o <;> cases p <;> decide

end Talmud.YoseAndTheNewFestivalBeer
