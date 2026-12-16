import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:16. The subject is the father of Rav Aha. The following patronymic identifies that father as Rav Ika. The model records only the stated relationship. The second relationship runs back to the same father. No further generation is identified in this fragment. -/
namespace Talmud.TheFatherInTheDoubleKinshipFormula
open Catalog

def words : List String := ["אבוה", "דרב", "אחא", "בריה", "דרב", "איקא"]

abbrev father107 (p : Person) : Option Person := if p = «rav-aha-b-rav-iqa» then some «rav-ika-father-of-rav-aha» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 1).take 2 = ["דרב", "אחא"]) else
  if p = «rav-ika-father-of-rav-aha» then decide ((words.drop 4).take 2 = ["דרב", "איקא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ika-father-of-rav-aha» = true ∧
     (words.drop 0).take 3 = ["אבוה", "דרב", "אחא"] ∧
     (words.drop 3).take 3 = ["בריה", "דרב", "איקא"]) ∧
    (father107 «rav-aha-b-rav-iqa» = some «rav-ika-father-of-rav-aha» ∧ «rav-aha-b-rav-iqa» ≠ «rav-ika-father-of-rav-aha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ika-father-of-rav-aha» = true ∧
     (words.drop 1).take 5 = ["דרב", "אחא", "בריה", "דרב", "איקא"]) ∧
    ((father107 «rav-aha-b-rav-iqa»).bind father107 = none ∧ words.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFatherInTheDoubleKinshipFormula
