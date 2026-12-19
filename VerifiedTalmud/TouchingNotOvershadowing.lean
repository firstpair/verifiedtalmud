import VerifiedTalmud.Catalog
/-! 125a:3–4. The flag says whether touching. No olive-bulk of flesh. -/
namespace Talmud.TouchingNotOvershadowing
open Catalog

def paragraph3 : List String := ["גמ׳", "נוגע", "אין", "אבל", "מאהיל", "לא"]
def paragraph4 : List String := ["היכי", "דמי", "אי", "דאיכא", "כזית", "בשר", "באהל", "נמי", "ליטמא", "דליכא", "כזית", "בשר"]

def words : List String := paragraph3 ++ paragraph4
abbrev impure3971 (touch : Bool) : Bool := touch

theorem textualCase  :
    ((words.drop 0).take 6 = ["גמ׳", "נוגע", "אין", "אבל", "מאהיל", "לא"]) ∧
    (impure3971 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["דליכא", "כזית", "בשר"]) ∧
    (impure3971 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchingNotOvershadowing
