import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:25. Recover the three words immediately before the question marker in the Chronicles citation. Compare the two spans without supplying an answer to the unfinished question about human agency. -/
namespace Talmud.TheSonsOfUlamAndTheRepeatedPhrase
open Catalog

def words : List String := ["(דברי", "הימים", "א", "ח,", "מ)", "ויהיו", "בני", "אולם", "אנשים", "גבורי", "חיל", "דורכי", "קשת", "ומרבים", "בנים", "ובני", "בנים", "וכי", "בידו", "של", "אדם", "להרבות", "בנים", "ובני", "בנים", "אלא", "מתוך"]

abbrev descendants61 (n : Nat) := (words.drop n).take 3
abbrev question61 := words.idxOf "וכי"

def inPassage (p : Person) : Bool :=
  if p = «ulam-of-benjamin» then decide ((words.drop 7).take 1 = ["אולם"]) else
  false

theorem textualCase  :
    (inPassage «ulam-of-benjamin» = true ∧
     (words.drop 5).take 6 = ["ויהיו", "בני", "אולם", "אנשים", "גבורי", "חיל"] ∧
     (words.drop 13).take 4 = ["ומרבים", "בנים", "ובני", "בנים"]) ∧
    (descendants61 (question61 - 3) = ["בנים","ובני","בנים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulam-of-benjamin» = true ∧
     (words.drop 17).take 8 = ["וכי", "בידו", "של", "אדם", "להרבות", "בנים", "ובני", "בנים"]) ∧
    (descendants61 (question61+5) = descendants61 (question61-3) ∧ 3 ≤ question61) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSonsOfUlamAndTheRepeatedPhrase
