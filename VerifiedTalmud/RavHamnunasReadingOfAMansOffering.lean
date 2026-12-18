import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:13. The aligned reply identifies Rav Nahman as questioner and Rav Hamnuna as respondent from 103a:11. For an animal later offered, test the specific exclusion based on consecration of the estate. Compare two later offerings from property of the same type. Earlier inclusion in a consecrated estate matters. Other reasons to exclude a hide are outside the test. -/
namespace Talmud.RavHamnunasReadingOfAMansOffering
open Catalog

def words : List String := ["א\"ל", "אלא", "מר", "במאי", "מוקים", "לה", "א\"ל", "מוקמינא", "ליה", "במקדיש", "נכסיו"]

abbrev excluded1612 (allAssets included laterOffered : Bool) := allAssets && included && laterOffered
def inPassage (p : Person) : Bool := [«rav-nachman-b-yaakov»,«rav-hamnuna-unspecified-bavli»].contains p

theorem textualCase (a i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 0).take 11 = ["א\"ל", "אלא", "מר", "במאי", "מוקים", "לה", "א\"ל", "מוקמינא", "ליה", "במקדיש", "נכסיו"]) ∧
    (excluded1612 a i true = true ↔ a = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 7).take 4 = ["מוקמינא", "ליה", "במקדיש", "נכסיו"]) ∧
    (excluded1612 true i true ≠ excluded1612 false i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RavHamnunasReadingOfAMansOffering
