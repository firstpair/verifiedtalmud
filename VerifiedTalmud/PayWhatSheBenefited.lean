import VerifiedTalmud.Catalog
/-! 20b:1–2. The flag says whether she benefited. Pays what she benefited. -/
namespace Talmud.PayWhatSheBenefited
open Catalog

def paragraph1 : List String := ["הא", "איתהנית"]
def paragraph2 : List String := ["א\"ל", "מתניתין", "היא", "הי", "מתניתין", "א\"ל", "לכי", "תשמש", "לי", "שקל", "סודריה", "כרך", "ליה", "א\"ל", "אם", "נהנית", "משלמת", "מה", "שנהנית"]

def words : List String := paragraph1 ++ paragraph2
abbrev pays3754 (benefited : Bool) : Bool := benefited

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "איתהנית"]) ∧
    (pays3754 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["אם", "נהנית", "משלמת", "מה", "שנהנית"]) ∧
    (pays3754 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PayWhatSheBenefited
