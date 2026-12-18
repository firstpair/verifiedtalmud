import VerifiedTalmud.Catalog
import VerifiedTalmud.PeaceOfferingPrecedence
/-! 11b:15. Check the comparison in 11b:14 against the preceding proof. The other mishna mentions the distinction while ranking the peace offering ahead of the firstborn. Use the first coordinate for primary exposition and the second for incidental use. The text assigns opposite roles to the two occurrences. -/
namespace Talmud.PrimaryTeachingAndIncidentalPrecedence
open Catalog

def words : List String := ["הא", "עיקר", "ההיא", "אגררא", "נסבה:"]

abbrev citation1611 := (Talmud.PeaceOfferingPrecedence.words.drop 3).take 4
abbrev role1611 (here : Bool) := if here then (true,false) else (false,true)

theorem textualCase  :
    ((words.drop 0).take 5 = ["הא", "עיקר", "ההיא", "אגררא", "נסבה:"]) ∧
    (citation1611 = ["שלמים","קודמים","את","הבכור"] ∧ role1611 false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 5 = ["הא", "עיקר", "ההיא", "אגררא", "נסבה:"]) ∧
    ((role1611 h).1 = (role1611 (!h)).2 ∧ (role1611 h).1 ≠ (role1611 (!h)).1) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PrimaryTeachingAndIncidentalPrecedence
