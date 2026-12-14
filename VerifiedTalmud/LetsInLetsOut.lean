import VerifiedTalmud.Catalog
/-! 49a:5–6. Any hole that lets liquid in lets it out, and there is one that lets out but not in. Every limb that has a nail has a bone, and there is a limb with a bone and no nail. -/
namespace Talmud.LetsInLetsOut
open Catalog

def paragraph5 : List String := ["מתני׳", "כיוצא", "בו", "כל", "כלי", "חרס", "שהוא", "מכניס", "מוציא", "ויש", "שמוציא", "ואינו", "מכניס"]
def paragraph6 : List String := ["כל", "אבר", "שיש", "בו", "צפורן", "יש", "בו", "עצם", "ויש", "שיש", "בו", "עצם", "ואין", "בו", "צפורן"]

def words : List String := paragraph5 ++ paragraph6
abbrev letsOut (letsIn other : Bool) : Bool := letsIn || other
abbrev hasBone (hasNail other : Bool) : Bool := hasNail || other

theorem textualCase (o : Bool) :
    ((words.drop 6).take 3 = ["שהוא", "מכניס", "מוציא"]) ∧
    (letsOut true o = true ∧ letsOut false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 13).take 8 = ["כל", "אבר", "שיש", "בו", "צפורן", "יש", "בו", "עצם"]) ∧
    (hasBone true o = true ∧ hasBone false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LetsInLetsOut
