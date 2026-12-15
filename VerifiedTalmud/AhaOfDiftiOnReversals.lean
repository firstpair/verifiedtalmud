import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:5. The edition identifies Rav Aḥa of Difti. The saying discounts a quick change from adverse to favorable treatment. True denotes favorable treatment. The other half discounts a rapid change in the opposite direction. Switching both signs preserves the test for a reversal. The aphorism is not a prediction of permanent success. -/
namespace Talmud.AhaOfDiftiOnReversals
open Catalog

def words : List String := ["קרי", "רב", "אחא", "אנפשיה", "כל", "המריעין", "לו", "לא", "במהרה", "מטיבין", "לו", "וכל", "המטיבין", "לו", "לא", "במהרה", "מריעין", "לו"]

abbrev quickReversal (initial later : Bool) := initial != later

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 1).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 0).take 4 = ["קרי", "רב", "אחא", "אנפשיה"] ∧
     (words.drop 4).take 7 = ["כל", "המריעין", "לו", "לא", "במהרה", "מטיבין", "לו"]) ∧
    (quickReversal false true = true ∧ quickReversal false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 11).take 7 = ["וכל", "המטיבין", "לו", "לא", "במהרה", "מריעין", "לו"]) ∧
    (quickReversal a b = quickReversal (!a) (!b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AhaOfDiftiOnReversals
