import VerifiedTalmud.Catalog
/-! 121b:9. The first clause denies food impurity in the stated incomplete case. This alone leaves the truth of the broader negation dependent on other categories. While the animal is still moving, the second clause denies all impurity. In particular this implies the narrower denial for food. -/
namespace Talmud.TheScopeOfTwoNegativeImpurityClauses
open Catalog

def words : List String := ["שחט", "בה", "אחד", "או", "רוב", "אחד", "אינה", "מטמאה", "טומאת", "אוכלין", "נחרה", "אין", "בה", "טומאה", "של", "כלום"]

abbrev neither154 (food other : Bool) := !food && !other

theorem textualCase (o : Bool) :
    ((words.drop 0).take 6 = ["שחט", "בה", "אחד", "או", "רוב", "אחד"] ∧
     (words.drop 6).take 4 = ["אינה", "מטמאה", "טומאת", "אוכלין"]) ∧
    (neither154 false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f o : Bool) :
    ((words.drop 10).take 6 = ["נחרה", "אין", "בה", "טומאה", "של", "כלום"]) ∧
    (neither154 f o = true → f = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.TheScopeOfTwoNegativeImpurityClauses
