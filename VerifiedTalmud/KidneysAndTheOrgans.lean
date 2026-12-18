import VerifiedTalmud.Catalog
/-! 61a:28–29. Ecclesiastes 10:2: the wise heart is on the right. Kidneys, heart, tongue, mouth, esophagus and trachea. -/
namespace Talmud.KidneysAndTheOrgans
open Catalog

def paragraph28 : List String := ["ת\"ר", "שתי", "כליות", "יש", "בו", "באדם", "אחת", "יועצתו", "לטובה", "ואחת", "יועצתו", "לרעה", "ומסתברא", "דטובה", "לימינו", "ורעה", "לשמאלו", "דכתיב", "(קהלת", "י,", "ב)", "לב", "חכם", "לימינו", "ולב", "כסיל", "לשמאלו:"]
def paragraph29 : List String := ["תנו", "רבנן", "כליות", "יועצות", "לב", "מבין", "לשון", "מחתך", "פה", "גומר", "ושט", "מכניס", "ומוציא", "כל", "מיני", "מאכל", "קנה", "מוציא", "קול"]

def words : List String := paragraph28 ++ paragraph29
abbrev side2444 (good : Bool) : String := if good then "right" else "left"
abbrev organs2444 : List String := ["kidneys","heart","tongue","mouth","esophagus","trachea"]

theorem textualCase  :
    ((words.drop 12).take 5 = ["ומסתברא", "דטובה", "לימינו", "ורעה", "לשמאלו"]) ∧
    (side2444 true = "right" ∧ side2444 false = "left") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 8 = ["כליות", "יועצות", "לב", "מבין", "לשון", "מחתך", "פה", "גומר"]) ∧
    (organs2444.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KidneysAndTheOrgans
