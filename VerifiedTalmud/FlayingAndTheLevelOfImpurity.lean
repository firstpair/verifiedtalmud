import VerifiedTalmud.Catalog
/-! 123b:7. The person can have rabbinic impurity, but a carcass ordinarily supplies Torah impurity. The test asks whether a rabbinic case has been supplied. The answer specifies a properly slaughtered animal found to be a tereifa. Its impurity here is rabbinic. -/
namespace Talmud.FlayingAndTheLevelOfImpurity
open Catalog

def words : List String := ["תינח", "טמא", "בטהורה", "טהור", "בטמאה", "טומאה", "דאורייתא", "היא", "בטרפה"]

abbrev fits598 (rabbinicPerson animalSource slaughteredTereifa : Bool) := if animalSource then slaughteredTereifa else rabbinicPerson

theorem textualCase  :
    ((words.drop 0).take 3 = ["תינח", "טמא", "בטהורה"] ∧
     (words.drop 3).take 5 = ["טהור", "בטמאה", "טומאה", "דאורייתא", "היא"]) ∧
    (fits598 true false false = true ∧ fits598 true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 8).take 1 = ["בטרפה"]) ∧
    (fits598 p true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FlayingAndTheLevelOfImpurity
