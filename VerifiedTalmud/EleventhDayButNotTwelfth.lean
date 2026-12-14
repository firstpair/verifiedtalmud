import VerifiedTalmud.Catalog
/-! 73a:5–6. The number counts the days after the seven days of menstruation. The eleventh day is included, since bleeding on it is fit for counting seven clean days. The twelfth day is excluded, since it is not fit for counting after “or if she has a discharge”. -/
namespace Talmud.EleventhDayButNotTwelfth
open Catalog

def paragraph5 : List String := ["ומנין", "לרבות", "אחד", "עשר", "ת\"ל", "בלא", "עת", "נדתה", "יכול", "שאני", "מרבה", "אף", "שנים", "עשר", "אמרת", "לאו"]
def paragraph6 : List String := ["ומה", "ראית", "לרבות", "אחד", "עשר", "ולהוציא", "שנים", "עשר", "מרבה", "אני", "אחד", "עשר", "שראוי", "לספירת", "או", "כי", "תזוב", "ומוציא", "אני", "י\"ב", "שאין", "ראוי", "לספירת", "או", "כי", "תזוב"]

def words : List String := paragraph5 ++ paragraph6
abbrev zavaDay (d : Nat) : Prop := d ≤ 11

theorem textualCase (d : Nat) :
    ((words.drop 0).take 4 = ["ומנין", "לרבות", "אחד", "עשר"]) ∧
    (d = 11 → zavaDay d) := by
  refine ⟨by decide, ?_⟩
  unfold zavaDay
  omega

theorem consequence (d : Nat) :
    ((words.drop 33).take 3 = ["ומוציא", "אני", "י\"ב"]) ∧
    (d = 12 → ¬ zavaDay d) := by
  refine ⟨by decide, ?_⟩
  unfold zavaDay
  omega

end Talmud.EleventhDayButNotTwelfth
