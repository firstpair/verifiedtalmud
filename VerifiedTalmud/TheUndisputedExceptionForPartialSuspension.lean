import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90a:5. Continue Rav Hamnuna’s reconstruction from 90a:4. Test only this exemption, requiring retention and cancellation of parts of a commandment outside idolatry. Failure of this test leaves the case to the dispute outlined above. It does not establish liability. -/
namespace Talmud.TheUndisputedExceptionForPartialSuspension
open Catalog

def words : List String := ["אבל", "קיום", "מקצת", "וביטול", "מקצת", "דבשאר", "מצות", "דברי", "הכל", "פטור"]

abbrev exception1592 (idolatry retains cancels : Bool) := !idolatry && retains && cancels
def inPassage (p : Person) : Bool := [«rav-hamnuna-unspecified-bavli»].contains p

theorem textualCase (i r c : Bool) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 0).take 10 = ["אבל", "קיום", "מקצת", "וביטול", "מקצת", "דבשאר", "מצות", "דברי", "הכל", "פטור"]) ∧
    (exception1592 i r c = true ↔ i = false ∧ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 5).take 5 = ["דבשאר", "מצות", "דברי", "הכל", "פטור"]) ∧
    (exception1592 false r c ≠ exception1592 true r c ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.TheUndisputedExceptionForPartialSuspension
