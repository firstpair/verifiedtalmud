import VerifiedTalmud.Catalog
/-! 29a:5–6. The flag says whether paid. Like a laborer. -/
namespace Talmud.PaidJudgeVoid
open Catalog

def paragraph5 : List String := ["מתני׳", "הנוטל", "שכרו", "לדון", "דיניו", "בטילים", "להעיד", "עדותיו", "בטילין", "להזות", "ולקדש", "מימיו", "מי", "מערה", "אפרו", "אפר", "מקלה"]
def paragraph6 : List String := ["אם", "היה", "כהן", "מטמאהו", "מתרומתו", "מאכילו", "ומשקו", "וסכו", "ואם", "היה", "זקן", "מרכיבו", "על", "החמור", "ונותן", "לו", "שכרו", "כפועל:"]

def words : List String := paragraph5 ++ paragraph6
abbrev valid4386 (paid : Bool) : Bool := !paid

theorem textualCase  :
    ((words.drop 1).take 5 = ["הנוטל", "שכרו", "לדון", "דיניו", "בטילים"]) ∧
    (valid4386 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["ונותן", "לו", "שכרו", "כפועל:"]) ∧
    (valid4386 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaidJudgeVoid
