import VerifiedTalmud.Catalog
/-! 32b:2. The flags mark a city named in the list and another city with the same name elsewhere. Rava reads the location as excluding the namesake. They have no namesakes, so no location is needed. -/
namespace Talmud.GamlaInGalileeGedudInTransjordan
open Catalog

def words : List String := ["רבא", "אמר", "גמלא", "בגליל", "לאפוקי", "גמלא", "דשאר", "ארצות", "גדוד", "בעבר", "הירדן", "לאפוקי", "גדוד", "דשאר", "ארצות", "אינך", "דלא", "איכא", "דכותייהו", "לא", "איצטריך", "ליה"]

abbrev specified (named hasNamesake : Bool) : Bool := named && hasNamesake

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["גמלא", "בגליל", "לאפוקי", "גמלא", "דשאר", "ארצות"]) ∧
    (specified true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["אינך", "דלא", "איכא", "דכותייהו", "לא", "איצטריך", "ליה"]) ∧
    (specified n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.GamlaInGalileeGedudInTransjordan
