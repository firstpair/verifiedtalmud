import VerifiedTalmud.Catalog
/-! 152b:6. At 152b:5 Rav favors the first recipient and Shmuel the second. At 152b:7 one might otherwise allow Rav to concede here. Hold the earlier dispute fixed and vary Rav’s extension. With only the successive gifts report, Shmuel might concede to Rav where the deed records acquisition. The flag marks that possible concession in the earlier case. -/
namespace Talmud.WhyBothGiftDisputesAreReported
open Catalog

def words : List String := ["והא", "אפליגו", "בה", "חדא", "זימנא", "במתנת", "שכיב", "מרע", "שכתוב", "בה", "קנין"]

def context152bp5 : List String := ["רב", "אמר", "ראשון", "קנה", "הרי", "היא", "כמתנת", "בריא", "ושמואל", "אמר", "שני", "קנה", "הרי", "היא", "כמתנת", "שכיב", "מרע"]
abbrev dispute2035 (ravFirst shmuelFirst : Bool) := ravFirst && !shmuelFirst
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context152bp5.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context152bp5.drop 8).take 1 = ["ושמואל"]) else
  false

theorem textualCase (extendRav : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["והא", "אפליגו", "בה", "חדא", "זימנא"]) ∧
    ((dispute2035 true false && !dispute2035 extendRav false) = true ↔ extendRav = false) := by
  refine ⟨by decide, ?_⟩
  cases extendRav <;> decide

theorem consequence (concede : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["במתנת", "שכיב", "מרע", "שכתוב", "בה", "קנין"]) ∧
    ((dispute2035 true false && !dispute2035 true concede) = true ↔ concede = true) := by
  refine ⟨by decide, ?_⟩
  cases concede <;> decide

end Talmud.WhyBothGiftDisputesAreReported
