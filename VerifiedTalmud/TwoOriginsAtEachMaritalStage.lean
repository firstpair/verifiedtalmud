import VerifiedTalmud.Catalog
/-! 58b:3. The second coordinate records whether the union came through the brother. Forgetting it merges the two completed marriages and likewise the two betrothals. The preceding answer assumes a levirate declaration. Its betrothal case shares a stage with ordinary betrothal while retaining a different origin. Both coordinates are needed for equality. -/
namespace Talmud.TwoOriginsAtEachMaritalStage
open Catalog

def words : List String := ["אי", "הכי", "היינו", "ארוסה", "ולטעמיך", "נשואה", "וכנוסה", "לאו", "חדא", "מילתא", "היא", "אלא", "נשואה", "דידיה", "וכנוסה", "דחבריה", "הכא", "נמי", "ארוסה", "דידיה", "ושומרת", "יבם", "דחבריה"]

abbrev category943 (married inherited : Bool) := (married, inherited)

theorem textualCase (m : Bool) :
    ((words.drop 12).take 4 = ["נשואה", "דידיה", "וכנוסה", "דחבריה"]) ∧
    ((category943 m false).1 = (category943 m true).1 ∧ category943 m false ≠ category943 m true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m i n j : Bool) :
    ((words.drop 18).take 5 = ["ארוסה", "דידיה", "ושומרת", "יבם", "דחבריה"]) ∧
    (category943 m i = category943 n j ↔ m = n ∧ i = j) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> cases n <;> cases j <;> decide

end Talmud.TwoOriginsAtEachMaritalStage
