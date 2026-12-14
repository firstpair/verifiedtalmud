import VerifiedTalmud.Catalog
/-! 5a:7. Only eating; flags: he used the eating formula, the benefit is eating. Then even benefit is prohibited. -/
namespace Talmud.WhatIEatOfYours
open Catalog

def words : List String := ["אלא", "מעיקרא", "דשמואל", "הכי", "איתמר", "טעמא", "דאמר", "שאני", "אוכל", "לך", "ושאני", "טועם", "לך", "הוא", "דאין", "הוא", "אסור", "אלא", "באכילה", "הא", "מודרני", "ממך", "אסור", "אפילו", "בהנאה"]

abbrev prohibits (saidEat isEating : Bool) : Bool := isEating || !saidEat

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["דשמואל", "הכי", "איתמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 9 = ["ושאני", "טועם", "לך", "הוא", "דאין", "הוא", "אסור", "אלא", "באכילה"]) ∧
    (prohibits true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 6 = ["הא", "מודרני", "ממך", "אסור", "אפילו", "בהנאה"]) ∧
    (prohibits false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhatIEatOfYours
