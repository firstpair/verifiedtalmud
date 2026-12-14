import VerifiedTalmud.Catalog
/-! 117b:12–13. The first flag marks a third party pursuing in order to rescue. The second marks vessels belonging to the pursuer. The paragraph says this is not strict law but a rule so that people will rescue. -/
namespace Talmud.RescuerBreakingVessels
open Catalog

def paragraph12 : List String := ["ונרדף", "ששיבר", "את", "הכלים", "של", "רודף", "פטור", "שלא", "יהא", "ממונו", "חביב", "עליו", "מגופו", "אבל", "של", "כל", "אדם", "חייב", "דאסור", "להציל", "עצמו", "בממון", "חבירו"]
def paragraph13 : List String := ["ורודף", "שהיה", "רודף", "אחר", "רודף", "להציל", "ושבר", "כלים", "בין", "של", "נרדף", "בין", "של", "כל", "אדם", "פטור", "ולא", "מן", "הדין", "אלא", "שאם", "אי", "אתה", "אומר", "כן", "אין", "לך", "אדם", "שמציל", "את", "חבירו", "מן", "הרודף:"]

def words : List String := paragraph12 ++ paragraph13
abbrev exempt (rescuer vesselsOfPursuer : Bool) := rescuer || vesselsOfPursuer

theorem textualCase (p : Bool) :
    ((words.drop 13).take 5 = ["אבל", "של", "כל", "אדם", "חייב"]) ∧
    (exempt false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 31).take 8 = ["בין", "של", "נרדף", "בין", "של", "כל", "אדם", "פטור"]) ∧
    (exempt true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RescuerBreakingVessels
