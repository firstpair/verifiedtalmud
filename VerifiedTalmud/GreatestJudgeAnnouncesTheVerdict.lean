import VerifiedTalmud.Catalog
/-! 42a:17–19. Rank 0 is the greatest of the judges; the flag marks a matter of the court. It is better to be shamed by oneself than by others, so the announcement falls to him. A court matter rests on the greatest judge, as he also pronounces “so-and-so, you are exempt”. Outside a court matter nothing requires him to speak. -/
namespace Talmud.GreatestJudgeAnnouncesTheVerdict
open Catalog

def paragraph17 : List String := ["אין", "אינו", "דומה", "מתבייש", "מעצמו", "למתבייש", "מאחרים"]
def paragraph18 : List String := ["איכא", "דאמרי", "אי", "אמרת", "בשלמא", "קש", "דינא", "היינו", "דאינו", "דומה", "מתבייש", "מעצמו", "למתבייש", "מאחרים", "אלא", "אי", "אמרת", "חכם", "דינא", "גדול", "אשבוחי", "משבח", "נפשיה", "והכתיב", "(משלי", "כז,", "ב)", "יהללך", "זר", "ולא", "פיך"]
def paragraph19 : List String := ["שאני", "מילתא", "דבי", "דינא", "דאגדול", "רמיא", "כדתנן", "גמרו", "את", "הדבר", "היו", "מכניסין", "אותן", "גדול", "שבדיינין", "אומר", "איש", "פלוני", "אתה", "זכאי", "איש", "פלוני", "אתה", "חייב:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev greatestSpeaks (rank : Nat) (courtMatter : Bool) : Bool := courtMatter && decide (rank = 0)

theorem textualCase (c : Bool) :
    ((words.drop 1).take 6 = ["אינו", "דומה", "מתבייש", "מעצמו", "למתבייש", "מאחרים"]) ∧
    (greatestSpeaks 0 c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Nat) :
    ((words.drop 38).take 6 = ["שאני", "מילתא", "דבי", "דינא", "דאגדול", "רמיא"]) ∧
    (greatestSpeaks r false = false) := by
  refine ⟨by decide, ?_⟩
  simp [greatestSpeaks]

end Talmud.GreatestJudgeAnnouncesTheVerdict
