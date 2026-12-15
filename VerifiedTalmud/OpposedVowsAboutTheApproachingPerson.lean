import VerifiedTalmud.Catalog
/-! 31b:1–2. The first two speakers assert opposite identities of the same approaching person. Exactly one prediction holds. Limit the comparison to the first pair. In this model accepting the mistaken declaration is necessary and sufficient for both vows to bind. -/
namespace Talmud.OpposedVowsAboutTheApproachingPerson
open Catalog

def paragraph1 : List String := ["ואחד", "בא", "כנגדן", "ואמר", "אחד", "הריני", "נזיר", "שזה", "פלוני", "ואחד", "אמר", "הריני", "נזיר", "שאין", "זה", "פלוני", "הריני", "נזיר", "שאחד", "מכם", "נזיר", "שאין", "אחד", "מכם", "נזיר", "ששניכם", "נזירים", "שכולכם", "נזירים", "בש\"א", "כולם", "נזירים"]
def paragraph2 : List String := ["והא", "הכא", "הקדש", "בטעות", "הוא", "וקתני", "כולם", "נזירים", "אמרי", "סברי", "ב\"ש", "הקדש", "בטעות", "הוי", "הקדש", "הכא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev accurate (affirm identity : Bool) := affirm == identity
abbrev binding (acceptError affirm identity : Bool) := acceptError || accurate affirm identity

theorem textualCase (i : Bool) :
    ((words.drop 5).take 4 = ["הריני", "נזיר", "שזה", "פלוני"] ∧
     (words.drop 11).take 5 = ["הריני", "נזיר", "שאין", "זה", "פלוני"]) ∧
    (accurate true i ≠ accurate false i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e i : Bool) :
    ((words.drop 30).take 2 = ["כולם", "נזירים"] ∧
     (words.drop 43).take 4 = ["הקדש", "בטעות", "הוי", "הקדש"]) ∧
    ((binding e true i = true ∧ binding e false i = true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.OpposedVowsAboutTheApproachingPerson
