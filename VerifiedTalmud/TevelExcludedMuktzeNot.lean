import VerifiedTalmud.Catalog
/-! 48a:2–3. The flags mark produce forbidden to Israel and a prohibition inherent in the thing itself. “From what is permitted to Israel” excludes untithed produce, whose own prohibition forbids it. Set-aside is forbidden because of something else, not by its own prohibition, so the analogy to untithed produce does not exclude it. -/
namespace Talmud.TevelExcludedMuktzeNot
open Catalog

def paragraph2 : List String := ["ממשקה", "ישראל", "מן", "המותר", "לישראל", "מכאן", "אמרו", "אין", "מביאין", "נסכין", "מן", "הטבל"]
def paragraph3 : List String := ["יכול", "לא", "יביא", "מן", "המוקצה", "אמרת", "מה", "טבל", "מיוחד", "שאיסור", "גופו", "גרם", "לו", "אף", "כל", "שאיסור", "גופו", "גרם", "לו", "יצא", "מוקצה", "שאין", "איסור", "גופו", "גרם", "לו", "אלא", "איסור", "דבר", "אחר", "גרם", "לו", "ואי", "אמרת", "איסור", "מוקצה", "דאורייתא", "מה", "לי", "איסור", "גופו", "מה", "לי", "איסור", "דבר", "אחר"]

def words : List String := paragraph2 ++ paragraph3
abbrev excluded (prohibited intrinsic : Bool) : Bool := prohibited && intrinsic

theorem textualCase (p : Bool) :
    ((words.drop 7).take 5 = ["אין", "מביאין", "נסכין", "מן", "הטבל"]) ∧
    (excluded p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 31).take 5 = ["יצא", "מוקצה", "שאין", "איסור", "גופו"]) ∧
    (excluded p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TevelExcludedMuktzeNot
