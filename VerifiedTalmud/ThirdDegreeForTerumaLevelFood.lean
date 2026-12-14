import VerifiedTalmud.Catalog
/-! 33b:16–17. The flags mark food kept to the purity of teruma and food kept to the purity of sacred offerings. Only the former is meant. The Gemara infers that on this view such food has no third degree. -/
namespace Talmud.ThirdDegreeForTerumaLevelFood
open Catalog

def paragraph16 : List String := ["בחולין", "שנעשו", "על", "טהרת", "תרומה"]
def paragraph17 : List String := ["על", "טהרת", "תרומה", "אין", "על", "טהרת", "הקדש", "לא", "קסבר", "חולין", "שנעשו", "על", "טהרת", "הקדש", "לית", "בהו", "שלישי"]

def words : List String := paragraph16 ++ paragraph17
abbrev hasThirdDegree (terumaStandard sacredStandard : Bool) := terumaStandard && !sacredStandard

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["בחולין", "שנעשו", "על", "טהרת", "תרומה"]) ∧
    (hasThirdDegree true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 16).take 6 = ["על", "טהרת", "הקדש", "לית", "בהו", "שלישי"]) ∧
    (hasThirdDegree t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThirdDegreeForTerumaLevelFood
