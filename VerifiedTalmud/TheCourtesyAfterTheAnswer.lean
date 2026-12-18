import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.InterrogationOrExamination
/-! 41b:8. Rav Kahana and Rav Safra’s answer in 41b:5–7 distinguishes essential interrogation from supplementary examination when a witness lacks an answer. The students credit Rami bar Hama’s favorable reception. Contrast accepting all n answers with rejecting them all. The text gives no exact count for many. -/
namespace Talmud.TheCourtesyAfterTheAnswer
open Catalog

def words : List String := ["אמר", "להו", "אי", "הכי", "אמריתו", "בה", "טובא", "אמריתו", "בה", "אמרי", "ליה", "מטיבותיה", "דמר", "אמרינן", "בה", "טובא", "מנזיהותיה", "דמר", "לא", "אמרינן", "בה", "ולא", "חדא:"]

abbrev stands1711 := Talmud.InterrogationOrExamination.stands
abbrev credited1711 (accepted : Bool) (n : Nat) := if accepted then n else 0
def inPassage (p : Person) : Bool := [«rav-kahana-unspecified-bavli»,«rav-safra»,«rami-b-hama»].contains p

theorem textualCase (u : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 2).take 7 = ["אי", "הכי", "אמריתו", "בה", "טובא", "אמריתו", "בה"]) ∧
    (stands1711 true u ≠ stands1711 false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 11).take 5 = ["מטיבותיה", "דמר", "אמרינן", "בה", "טובא"] ∧
     (words.drop 21).take 2 = ["ולא", "חדא:"]) ∧
    (credited1711 true n ≠ credited1711 false n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  change n ≠ 0 ↔ 0 < n; omega

end Talmud.TheCourtesyAfterTheAnswer
