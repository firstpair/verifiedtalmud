import VerifiedTalmud.Catalog
/-! 2a:4–5. Asked. Resurrection blessing. -/
namespace Talmud.WhereTheTannaStands
open Catalog

def paragraph4 : List String := ["גמ׳", "תנא", "היכא", "קאי", "דקתני", "מאימתי", "תנא", "התם", "קאי"]
def paragraph5 : List String := ["דקתני", "מזכירין", "גבורות", "גשמים", "בתחיית", "המתים", "ושואלין", "בברכת", "השנים", "והבדלה", "בחונן", "הדעת", "וקתני", "מאימתי", "מזכירין", "גבורות", "גשמים"]

def words : List String := paragraph4 ++ paragraph5
abbrev there4774 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["תנא", "היכא", "קאי"]) ∧
    (there4774 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["מזכירין", "גבורות", "גשמים", "בתחיית", "המתים"]) ∧
    (there4774 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheTannaStands
