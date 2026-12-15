import VerifiedTalmud.Catalog
/-! 113a:1–2. The alternative is tested under the baraita’s assumption that the two verses cover different routes. Restrict the possibilities to the husband and the son as in the question. -/
namespace Talmud.TwoTransfersInNumbersThirtySix
open Catalog

def paragraph1 : List String := ["תניא", "אידך", "(במדבר", "לו,", "ט)", "ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר", "בסיבת", "הבעל", "הכתוב", "מדבר"]
def paragraph2 : List String := ["אתה", "אומר", "בסיבת", "הבעל", "או", "אינו", "אלא", "בסיבת", "הבן", "כשהוא", "אומר", "(במדבר", "לו,", "ז)", "ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "הרי", "הסיבת", "הבן", "אמור", "הא", "מה", "אני", "מקיים", "ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר", "בסיבת", "הבעל", "הכתוב", "מדבר"]

def words : List String := paragraph1 ++ paragraph2
inductive Route where | husband | son deriving DecidableEq
open Route
abbrev accounts (seven nine : Route) := seven = son ∧ seven ≠ nine

theorem textualCase  :
    ((words.drop 11).take 4 = ["בסיבת", "הבעל", "הכתוב", "מדבר"] ∧
     (words.drop 19).take 5 = ["או", "אינו", "אלא", "בסיבת", "הבן"]) ∧
    (¬ accounts son son) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Route) :
    ((words.drop 37).take 4 = ["הרי", "הסיבת", "הבן", "אמור"] ∧
     (words.drop 51).take 4 = ["בסיבת", "הבעל", "הכתוב", "מדבר"]) ∧
    (accounts a b ↔ a = son ∧ b = husband) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoTransfersInNumbersThirtySix
