import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4b:3. The aligned explanation expands the abbreviation to Yehuda ben Roetz and proposes shared reliance on vocalization. Test the inference in a two-route model where another reason might yield the same ruling. This alternative is a logical control. -/
namespace Talmud.TheProposedAgreementWithBenRoetz
open Catalog

def words : List String := ["ור\"י", "בן", "רועץ", "לא", "פליגי", "רבנן", "עליה"]

abbrev teacher := «rabbi-yehudah-b-roetz»
abbrev agrees (sameReading independentReason : Bool) := sameReading || independentReason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-roetz» then decide ((words.drop 0).take 3 = ["ור\"י", "בן", "רועץ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-roetz» = true ∧
     (words.drop 0).take 7 = ["ור\"י", "בן", "רועץ", "לא", "פליגי", "רבנן", "עליה"]) ∧
    (teacher = «rabbi-yehudah-b-roetz» ∧ agrees true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-roetz» = true ∧
     (words.drop 3).take 4 = ["לא", "פליגי", "רבנן", "עליה"]) ∧
    ((agrees false a = false ↔ a = false) ∧ agrees true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheProposedAgreementWithBenRoetz
