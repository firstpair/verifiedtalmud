import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 28b:21–22. Three brothers, of whom two married the two sisters and died. The remaining brother is the yavam. Outcome 1: he may marry the other sister. Outcome 2: both perform ḥalitza and neither enters levirate marriage. The first flag marks a prohibition of forbidden relations to one of them; the second a prohibition of a commandment or of sanctity. -/
namespace Talmud.ThreeBrothersTwoSisters
open Catalog

def paragraph21 : List String := ["מתני׳", "שלשה", "אחין", "שנים", "מהן", "נשואין", "שתי", "אחיות", "או", "אשה", "ובתה", "או", "אשה", "ובת", "בתה", "או", "אשה", "ובת", "בנה", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ור\"ש", "פוטר"]
def paragraph22 : List String := ["היתה", "אחת", "מהן", "אסורה", "עליו", "איסור", "ערוה", "אסור", "בה", "ומותר", "באחותה", "איסור", "מצוה", "או", "איסור", "קדושה", "חולצות", "ולא", "מתייבמות:"]

def words : List String := paragraph21 ++ paragraph22
abbrev sisterOutcome (ervaToOne _mitzvaToOne : Bool) : Nat := if ervaToOne then 1 else 2


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph21.drop 24).take 2 = ["ור\"ש", "פוטר"]) else
  false

theorem textualCase (b m : Nat) :
    (participant «shimon-bar-yochai» = true) ∧
    (((words.drop 1).take 7 = ["שלשה", "אחין", "שנים", "מהן", "נשואין", "שתי", "אחיות"]) ∧
    (b = 3 → m = 2 → b - m = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «shimon-bar-yochai» = true) ∧
    (((words.drop 33).take 4 = ["אסור", "בה", "ומותר", "באחותה"] ∧
     (words.drop 37).take 8 = ["איסור", "מצוה", "או", "איסור", "קדושה", "חולצות", "ולא", "מתייבמות:"]) ∧
    (sisterOutcome true false = 1 ∧ sisterOutcome true true = 1 ∧ sisterOutcome false true = 2 ∧ sisterOutcome false false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBrothersTwoSisters
