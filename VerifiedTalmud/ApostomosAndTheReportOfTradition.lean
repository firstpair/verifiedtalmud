import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:14. Read the event clause up to the label of transmission. Preserve the spelling of the name on this folio. The single remaining word classifies the report as received tradition. The paragraph supplies no further derivation. -/
namespace Talmud.ApostomosAndTheReportOfTradition
open Catalog

def words : List String := ["שרף", "אפוסטמוס", "את", "התורה", "גמרא:"]

abbrev report67 := words.takeWhile (fun w => w != "גמרא:")

def inPassage (p : Person) : Bool :=
  if p = «apostomos» then decide ((words.drop 1).take 1 = ["אפוסטמוס"]) else
  false

theorem textualCase  :
    (inPassage «apostomos» = true ∧
     (words.drop 0).take 4 = ["שרף", "אפוסטמוס", "את", "התורה"]) ∧
    (report67.head? = some "שרף" ∧ report67[1]? = some "אפוסטמוס" ∧ report67.drop 2 = ["את","התורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «apostomos» = true ∧
     (words.drop 0).take 5 = ["שרף", "אפוסטמוס", "את", "התורה", "גמרא:"]) ∧
    (words.drop report67.length = ["גמרא:"] ∧ report67.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostomosAndTheReportOfTradition
