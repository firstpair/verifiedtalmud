import VerifiedTalmud.Catalog
/-! 36b:17–18. Compare the objection’s two possible exclusions for separate causes. The first excludes a discharge due to childbirth and the second excludes an involuntary one. The first reading alone includes the involuntary case while excluding childbirth. This reconstructs the challenge without deciding the subsequent discussion. -/
namespace Talmud.ProposedExclusionInTheNiddaObjection
open Catalog

def paragraph17 : List String := ["אי", "הכי", "נדה", "נמי", "נימא", "זובה", "זובה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]
def paragraph18 : List String := ["אתה", "אומר", "ולד", "או", "אינו", "אלא", "אונס", "כשהוא", "אומר", "(ויקרא", "טו,", "יט)", "ואשה", "כי", "תהיה", "זבה", "הרי", "אונס", "אמור", "הא", "מה", "אני", "מקיים", "זובה", "זובה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]

def words : List String := paragraph17 ++ paragraph18
abbrev proposed156 (child forced : Bool) := (!child, !forced)

theorem textualCase (c f : Bool) :
    ((words.drop 0).take 12 = ["אי", "הכי", "נדה", "נמי", "נימא", "זובה", "זובה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]) ∧
    ((proposed156 c f).1 ≠ (proposed156 c f).2 ↔ c ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence  :
    ((words.drop 28).take 3 = ["הרי", "אונס", "אמור"] ∧
     (words.drop 31).take 11 = ["הא", "מה", "אני", "מקיים", "זובה", "זובה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]) ∧
    (proposed156 false true = (true,false) ∧ proposed156 true false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProposedExclusionInTheNiddaObjection
