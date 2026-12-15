import VerifiedTalmud.Catalog
/-! 52b:16. Measure outward distances from a common baseline along one side. The line meets the farther projection. Only the two listed structures enter the comparison. Later wall qualifications are independent. -/
namespace Talmud.StraighteningTheCityEdge
open Catalog

def words : List String := ["מתני׳", "כיצד", "מעברין", "את", "הערים", "בית", "נכנס", "בית", "יוצא", "פגום", "נכנס", "פגום", "יוצא", "היו", "שם", "גדודיות", "גבוהות", "עשרה", "טפחים"]

abbrev edge (house turret : Nat) := max house turret

theorem textualCase (h t : Nat) :
    ((words.drop 1).take 8 = ["כיצד", "מעברין", "את", "הערים", "בית", "נכנס", "בית", "יוצא"] ∧
     (words.drop 9).take 4 = ["פגום", "נכנס", "פגום", "יוצא"]) ∧
    (edge h t ≥ h ∧ edge h t ≥ t) := by
  refine ⟨by decide, ?_⟩
  unfold edge; omega

theorem consequence (h t x : Nat) :
    ((words.drop 5).take 8 = ["בית", "נכנס", "בית", "יוצא", "פגום", "נכנס", "פגום", "יוצא"]) ∧
    ((h ≤ x ∧ t ≤ x) ↔ edge h t ≤ x) := by
  refine ⟨by decide, ?_⟩
  unfold edge; omega

end Talmud.StraighteningTheCityEdge
