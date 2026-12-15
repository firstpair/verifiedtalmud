import VerifiedTalmud.Catalog
/-! 25a:15. The first flag says Rav Huna is present, the second that he is in the same land. In Babylonia they could not raise their heads because of him. They took him to be alive: now that they had come to the Land of Israel, he followed them. Rabbi Asi is the catalog’s rabbi-assi entry. -/
namespace Talmud.RavHunaArrivesAfterThem
open Catalog

def words : List String := ["כי", "אסקוה", "להתם", "אמרו", "ליה", "לר'", "אמי", "ולר'", "אסי", "רב", "הונא", "אתי", "אמרו", "כי", "הוינן", "התם", "לא", "הוה", "לן", "לדלויי", "רישין", "מיניה", "השתא", "אתינן", "הכא", "אתא", "בתרין"]

abbrev overshadowed (hunaPresent sameLand : Bool) : Bool := hunaPresent && sameLand

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 5).take 2 = ["לר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 7).take 2 = ["ולר'", "אסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 9 = ["כי", "הוינן", "התם", "לא", "הוה", "לן", "לדלויי", "רישין", "מיניה"]) ∧
    (overshadowed true true = true ∧ overshadowed p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 22).take 5 = ["השתא", "אתינן", "הכא", "אתא", "בתרין"]) ∧
    (overshadowed p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavHunaArrivesAfterThem
