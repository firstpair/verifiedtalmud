import VerifiedTalmud.Catalog
/-! 19a:21–22. Track eligibility as a measuring example. Close indicates the spacing resembles a tied team. Model the added negative as excluding untied animals even if spaced closely. -/
namespace Talmud.TiedTeamsAndTheRedundantNegative
open Catalog

def paragraph21 : List String := ["וביניהן", "כמלוא", "שתי", "וכו':", "פשיטא", "כיון", "דתנא", "ליה", "דקשורות", "הוו", "אנן", "ידעינן", "דלא", "הוו", "מותרות"]
def paragraph22 : List String := ["מהו", "דתימא", "קשורות", "כעין", "קשורות", "אבל", "ממש", "לא", "קמ\"ל", "ולא", "מותרות:"]

def words : List String := paragraph21 ++ paragraph22
abbrev resembles (tied close : Bool) := tied || close
abbrev literal (tied _close : Bool) := tied

theorem textualCase (t c : Bool) :
    ((words.drop 17).take 6 = ["קשורות", "כעין", "קשורות", "אבל", "ממש", "לא"]) ∧
    (resembles t c ≠ literal t c ↔ t = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (t : Bool) :
    ((words.drop 23).take 3 = ["קמ\"ל", "ולא", "מותרות:"]) ∧
    (literal t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TiedTeamsAndTheRedundantNegative
