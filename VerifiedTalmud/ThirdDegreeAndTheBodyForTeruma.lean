import VerifiedTalmud.Catalog
/-! 34b:6–7. Degrees of impurity are counted. Eating third-degree food prepared in teruma purity leaves him at third degree for teruma, which disqualifies him from eating teruma. For sacred food the eater of third-degree food becomes second degree; for teruma he does not become second degree. -/
namespace Talmud.ThirdDegreeAndTheBodyForTeruma
open Catalog

def paragraph6 : List String := ["אמר", "עולא", "האוכל", "שלישי", "של", "חולין", "שנעשו", "על", "טהרת", "תרומה", "נפסל", "גופו", "מלאכול", "בתרומה"]
def paragraph7 : List String := ["מאי", "קמ\"ל", "תנינא", "שלישי", "שני", "לקדש", "ואין", "שני", "לתרומה", "בחולין", "שנעשו", "על", "טהרת", "תרומה", "שני", "הוא", "דלא", "הוי", "הא", "שלישי", "הוי"]

def words : List String := paragraph6 ++ paragraph7
abbrev bodyDegree (foodDegree : Nat) (forSacred : Bool) : Nat := if forSacred then foodDegree - 1 else if foodDegree ≤ 2 then foodDegree else 3

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 12 = ["האוכל", "שלישי", "של", "חולין", "שנעשו", "על", "טהרת", "תרומה", "נפסל", "גופו", "מלאכול", "בתרומה"]) ∧
    (bodyDegree 3 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 17).take 6 = ["שלישי", "שני", "לקדש", "ואין", "שני", "לתרומה"]) ∧
    (bodyDegree 3 true = 2 ∧ bodyDegree 3 false ≠ 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdDegreeAndTheBodyForTeruma
