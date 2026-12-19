import VerifiedTalmud.Catalog
/-! 61a:1–2. The flag says whether ten deep; not measured. Measured. -/
namespace Talmud.ConsecratedFieldDepths
open Catalog

def paragraph1 : List String := ["המקדיש", "שדהו", "בשעת", "היובל", "נותן", "בזרע", "חומר", "שעורים", "חמשים", "שקל", "כסף", "היו", "נקעים", "עמוקים", "עשרה", "טפחים", "או", "סלעים", "גבוהים", "עשרה", "טפחים", "אין", "נמדדין", "עמה", "פחות", "מכאן", "נמדדין", "עמה"]
def paragraph2 : List String := ["והוינן", "בה", "נהי", "דבהדי", "ארעא", "לא", "קדשו", "נקדשו", "באפי", "נפשייהו", "וכי", "תימא", "כמה", "דלא", "הוי", "בית", "כור", "לא", "חשיב", "ורמינהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev measured4857 (deep : Bool) : Bool := !deep

theorem textualCase  :
    ((words.drop 11).take 5 = ["היו", "נקעים", "עמוקים", "עשרה", "טפחים"]) ∧
    (measured4857 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["פחות", "מכאן", "נמדדין", "עמה"]) ∧
    (measured4857 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedFieldDepths
