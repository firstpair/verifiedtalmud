import VerifiedTalmud.Catalog
/-! 99b:12. For a distinct count of one forbidden item, assume the other items qualify for an ordinary numerical majority. This abstracts away from taste. The next side treats the sinew as a whole entity. This exception blocks this particular route to nullification for every number of other items. -/
namespace Talmud.WholeSinewAndMajority
open Catalog

def words : List String := ["גיד", "הנשה", "שנתבשל:", "וליבטול", "ברובא"]

def context100ap1 : List String := ["בריה", "שאני:"]
def majorityRule (whole : Bool) (other : Nat) :=
  !whole && decide (1 < other)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["גיד", "הנשה", "שנתבשל:", "וליבטול", "ברובא"]) ∧
    ((context100ap1.drop 0).take 2 = ["בריה", "שאני:"] ∧ (majorityRule false n = true ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [majorityRule]
  omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 2 = ["וליבטול", "ברובא"]) ∧
    ((context100ap1.drop 0).take 2 = ["בריה", "שאני:"] ∧ (majorityRule true n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [majorityRule]

end Talmud.WholeSinewAndMajority
