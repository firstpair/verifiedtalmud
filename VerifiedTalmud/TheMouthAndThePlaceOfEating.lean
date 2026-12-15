import VerifiedTalmud.Catalog
/-! 23b:1–3. If the mouth is not separate, use the surrounding site. Assume ordinary consumption in the mouth. Express the objection over the two site classes. Other possible forms of damage are outside this step. -/
namespace Talmud.TheMouthAndThePlaceOfEating
open Catalog

def paragraph1 : List String := ["כחצר", "הניזק", "דמי", "דאי", "כחצר", "המזיק", "דמי", "לימא", "ליה", "מאי", "בעי", "רפתך", "בפומא", "דכלבאי"]
def paragraph2 : List String := ["דאיבעיא", "להו", "פי", "פרה", "כחצר", "הניזק", "דמי", "או", "כחצר", "המזיק", "דמי"]
def paragraph3 : List String := ["ואי", "אמרת", "כחצר", "המזיק", "דמי", "שן", "דחייב", "רחמנא", "היכי", "משכחת", "לה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev inInjuredDomain (separate site : Bool) := !separate && site

theorem textualCase (s : Bool) :
    ((words.drop 9).take 5 = ["מאי", "בעי", "רפתך", "בפומא", "דכלבאי"] ∧
     (words.drop 16).take 9 = ["פי", "פרה", "כחצר", "הניזק", "דמי", "או", "כחצר", "המזיק", "דמי"]) ∧
    (inInjuredDomain true s ≠ inInjuredDomain false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 11 = ["ואי", "אמרת", "כחצר", "המזיק", "דמי", "שן", "דחייב", "רחמנא", "היכי", "משכחת", "לה"]) ∧
    (inInjuredDomain true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheMouthAndThePlaceOfEating
