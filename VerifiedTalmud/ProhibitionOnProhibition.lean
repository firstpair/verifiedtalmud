import VerifiedTalmud.Catalog
/-! 116a:10. The second flag records the principle that a prohibition applies to what is already forbidden. Forbidden fat and an animal that died are the already forbidden cases in the passage. -/
namespace Talmud.ProhibitionOnProhibition
open Catalog

def words : List String := ["קסבר", "רבי", "עקיבא", "איסור", "חל", "על", "איסור", "חלב", "ומתה", "לא", "צריכי", "קרא", "שליל", "גדי", "מעליא", "הוא", "אייתרו", "להו", "כולהו", "פרט", "לחיה", "ועוף", "ולבהמה", "טמאה:"]

abbrev takesEffect (alreadyForbidden stacking : Bool) := !alreadyForbidden || stacking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 7 = ["קסבר", "רבי", "עקיבא", "איסור", "חל", "על", "איסור"]) ∧
    (takesEffect a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 5 = ["חלב", "ומתה", "לא", "צריכי", "קרא"]) ∧
    (takesEffect true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProhibitionOnProhibition
