import VerifiedTalmud.Catalog
/-! 112a:2–3. Restrict the model to the two disputed situations. Following the women or children puts the case outside self-direction on either reading. These are competing readings. Agreement on the cited example leaves the question open. -/
namespace Talmud.SelfSubversionAndOutsideInfluence
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "הודחו", "מאליהן", "מהו", "וידיחו", "אמר", "רחמנא", "ולא", "שהודחו", "מאליהן", "או", "דילמא", "אפילו", "הודחו", "מאליהן"]
def paragraph3 : List String := ["ת\"ש", "הדיחוה", "נשים", "וקטנים", "אמאי", "ליהוי", "כהודחו", "מאליהן", "הנך", "בתר", "נפשייהו", "גרידי", "הני", "בתר", "נשים", "וקטנים", "גרידי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev city65 (includeSelf followsOthers : Bool) := includeSelf && !followsOthers

theorem textualCase (policy : Bool) :
    ((words.drop 17).take 3 = ["הדיחוה", "נשים", "וקטנים"] ∧
     (words.drop 24).take 9 = ["הנך", "בתר", "נפשייהו", "גרידי", "הני", "בתר", "נשים", "וקטנים", "גרידי:"]) ∧
    (city65 policy true = false) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

theorem consequence  :
    ((words.drop 2).take 3 = ["הודחו", "מאליהן", "מהו"] ∧
     (words.drop 8).take 8 = ["ולא", "שהודחו", "מאליהן", "או", "דילמא", "אפילו", "הודחו", "מאליהן"]) ∧
    (city65 true false ≠ city65 false false ∧ city65 true true = city65 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SelfSubversionAndOutsideInfluence
