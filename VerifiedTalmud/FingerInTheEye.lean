import VerifiedTalmud.Catalog
/-! 45a:3–4. The flag says whether under three. The Gemara asks. -/
namespace Talmud.FingerInTheEye
open Catalog

def paragraph3 : List String := ["פחות", "מכאן", "כנותן", "אצבע", "בעין", "איבעיא", "להו", "הני", "בתולין", "מיזל", "אזלי", "ואתו", "או", "דלמא", "אתצודי", "הוא", "דלא", "מתצדי", "עד", "לאחר", "ג'"]
def paragraph4 : List String := ["למאי", "נפקא", "מינה", "כגון", "שבעל", "בתוך", "ג'", "ומצא", "דם", "ובעל", "לאחר", "שלש", "ולא", "מצא", "דם", "אי", "אמרת", "מיזל", "אזלי", "ואתו", "שהות", "הוא", "דלא", "הויא", "להו"]

def words : List String := paragraph3 ++ paragraph4
abbrev restores3511 (underThree : Bool) : Bool := underThree

theorem textualCase  :
    ((words.drop 0).take 5 = ["פחות", "מכאן", "כנותן", "אצבע", "בעין"]) ∧
    (restores3511 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (restores3511 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FingerInTheEye
