import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:5–6. The first flag marks the view that second-degree impurity makes non-sacred food third-degree, the second that non-sacred food prepared for halla is treated like halla. On the first explanation the Rabbis forbid because second degree makes third. The flags are as above. Rav Mari: everyone agrees second degree does not make third in non-sacred food; the dispute is whether dough prepared for halla is like halla. With the first flag false, the outcome turns on the second. His father, Rav Kahana, is named only as a patronymic. -/
namespace Talmud.HallaDoughLikeHalla
open Catalog

def paragraph5 : List String := ["ומר", "סבר", "שני", "עושה", "שלישי", "בחולין"]
def paragraph6 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "דכולי", "עלמא", "אין", "שני", "עושה", "שלישי", "בחולין", "והכא", "בחולין", "הטבולין", "לחלה", "קמיפלגי", "מר", "סבר", "כחלה", "דמו", "ומר", "סבר", "לא", "כחלה", "דמו"]

def words : List String := paragraph5 ++ paragraph6
abbrev thirdDegree (secondMakesThird likeHalla : Bool) := secondMakesThird || likeHalla

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 7).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 0).take 6 = ["ומר", "סבר", "שני", "עושה", "שלישי", "בחולין"]) ∧
    (thirdDegree true h = true ∧ thirdDegree false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 12).take 7 = ["דכולי", "עלמא", "אין", "שני", "עושה", "שלישי", "בחולין"]) ∧
    (thirdDegree false true = true ∧ thirdDegree false false = false ∧ (thirdDegree false h = h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HallaDoughLikeHalla
