import VerifiedTalmud.Catalog
/-! 12b:9. The baraita may mean that if one loaf became impure the others remain fit, not that one left the courtyard; the flags mark impurity and leaving. It does not say “if it left”; the case of leaving is not stated, so no proof follows for it. -/
namespace Talmud.AbayeAsksIfTheLoafLeftOrBecameImpure
open Catalog

def words : List String := ["א\"ל", "אביי", "מי", "קתני", "הא", "יצאת", "דלמא", "הא", "נטמאת", "הנך", "כשרות"]

abbrev remainingFit (impure leftOut : Bool) : Bool := impure && !leftOut

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["דלמא", "הא", "נטמאת", "הנך", "כשרות"]) ∧
    (remainingFit true false = true ∧ remainingFit i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["מי", "קתני", "הא", "יצאת"]) ∧
    (remainingFit false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AbayeAsksIfTheLoafLeftOrBecameImpure
