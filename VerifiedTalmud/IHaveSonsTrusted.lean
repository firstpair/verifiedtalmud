import VerifiedTalmud.Catalog
/-! 64a:13–14. The flag says whether it permits; trusted. Permit, not forbid. -/
namespace Talmud.IHaveSonsTrusted
open Catalog

def paragraph13 : List String := ["מתני׳", "מי", "שאמר", "בשעת", "מיתתו", "יש", "לי", "בנים", "נאמן", "יש", "לי", "אחים", "אינו", "נאמן"]
def paragraph14 : List String := ["גמ׳", "אלמא", "נאמן", "להתיר", "ואין", "נאמן", "לאסור", "נימא", "מתניתין", "דלא", "כר'", "נתן"]

def words : List String := paragraph13 ++ paragraph14
abbrev trusted4898 (permits : Bool) : Bool := permits

theorem textualCase  :
    ((words.drop 5).take 4 = ["יש", "לי", "בנים", "נאמן"]) ∧
    (trusted4898 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אלמא", "נאמן", "להתיר", "ואין", "נאמן", "לאסור"]) ∧
    (trusted4898 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IHaveSonsTrusted
