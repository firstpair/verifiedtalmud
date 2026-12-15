import VerifiedTalmud.Catalog
/-! 29a:5–6. The flags mark that the rain stopped and that he finished his meal. He need not go back until he finishes. The flags mark that he awoke and that dawn rose. Read “until he awakens and dawn rises”: both are needed. -/
namespace Talmud.RainAndTheSleeperInTheSukka
open Catalog

def paragraph5 : List String := ["ת\"ר", "היה", "אוכל", "בסוכה", "וירדו", "גשמים", "וירד", "אין", "מטריחין", "אותו", "לעלות", "עד", "שיגמור", "סעודתו", "היה", "ישן", "תחת", "הסוכה", "וירדו", "גשמים", "וירד", "אין", "מטריחין", "אותו", "לעלות", "עד", "שיאור"]
def paragraph6 : List String := ["איבעיא", "להו", "עד", "שיעור", "או", "עד", "שיאור", "ת\"ש", "עד", "שיאור", "ויעלה", "עמוד", "השחר", "תרתי", "אלא", "אימא", "עד", "שיעור", "ויעלה", "עמוד", "השחר:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustReturnEater (rainStopped finishedMeal : Bool) : Bool := rainStopped && finishedMeal
abbrev mustReturnSleeper (wokeUp dawnRose : Bool) : Bool := wokeUp && dawnRose

theorem textualCase (r : Bool) :
    ((words.drop 7).take 7 = ["אין", "מטריחין", "אותו", "לעלות", "עד", "שיגמור", "סעודתו"]) ∧
    (mustReturnEater r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    ((words.drop 41).take 4 = ["אלא", "אימא", "עד", "שיעור"]) ∧
    (mustReturnSleeper w false = false ∧ mustReturnSleeper true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RainAndTheSleeperInTheSukka
