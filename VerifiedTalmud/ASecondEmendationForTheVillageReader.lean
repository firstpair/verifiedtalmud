import VerifiedTalmud.Catalog
/-! 19a:10. The aligned explanation identifies Rava. Use the villager in town from 19a:8–9 and compare the readings after the first emendation. The proposed second emendation requires reading with the townspeople. Compare agreement on the date in both possible schedules. -/
namespace Talmud.ASecondEmendationForTheVillageReader
open Catalog

def words : List String := ["ולאו", "תרוצי", "מתרצת", "תני", "קורא", "עמהן:"]

abbrev town1522 (revised datesSame : Bool) := revised || datesSame
def inPassage (p : Person) : Bool := [«rava»].contains p

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ולאו", "תרוצי", "מתרצת", "תני", "קורא", "עמהן:"]) ∧
    (town1522 false s ≠ town1522 true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["תני", "קורא", "עמהן:"]) ∧
    ((town1522 r true && town1522 r false) = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ASecondEmendationForTheVillageReader
