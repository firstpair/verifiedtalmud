import VerifiedTalmud.Catalog
/-! 53b:4–5. The flag says whether the phrase is redundant. A further evil. -/
namespace Talmud.BacksToTheSanctuary
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "ממשמע", "שנאמר", "(יחזקאל", "ח,", "טז)", "ופניהם", "קדמה", "איני", "יודע", "שאחוריהם", "אל", "היכל", "ה'"]
def paragraph5 : List String := ["אלא", "מה", "תלמוד", "לומר", "אחוריהם", "אל", "היכל", "ה'", "מלמד", "שהיו", "פורעין", "עצמן", "ומתריזין", "כלפי", "מטה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev extra2697 (redundant : Bool) : Bool := redundant

theorem textualCase  :
    ((words.drop 2).take 13 = ["ממשמע", "שנאמר", "(יחזקאל", "ח,", "טז)", "ופניהם", "קדמה", "איני", "יודע", "שאחוריהם", "אל", "היכל", "ה'"]) ∧
    (extra2697 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["מלמד", "שהיו", "פורעין", "עצמן", "ומתריזין", "כלפי", "מטה:"]) ∧
    (extra2697 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BacksToTheSanctuary
