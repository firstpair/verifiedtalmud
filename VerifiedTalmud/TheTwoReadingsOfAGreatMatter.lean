import VerifiedTalmud.Catalog
/-! 16a:12–13. Compare a matter involving a great person with a matter difficult to decide. The two predicates may hold independently. The competing account distinguishes command and performance. Under the two subject reading take the union with difficult cases and test what this adds. -/
namespace Talmud.TheTwoReadingsOfAGreatMatter
open Catalog

def paragraph12 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "דבר", "גדול", "דבריו", "של", "גדול", "אתה", "אומר", "דבריו", "של", "גדול", "או", "אינו", "אלא", "דבר", "הקשה", "כשהוא", "אומר", "הדבר", "הקשה", "הרי", "דבר", "קשה", "אמור", "הא", "מה", "אני", "מקיים", "דבר", "גדול", "דבריו", "של", "גדול"]
def paragraph13 : List String := ["והאי", "תנא", "תרי", "קראי", "למה", "לי", "חד", "לצואה", "בעלמא", "וחד", "לעשייה", "ואידך", "א\"כ", "לכתוב", "או", "גדול", "גדול", "או", "קשה", "קשה", "מאי", "גדול", "ומאי", "קשה", "שמע", "מינה", "תרתי"]

def words : List String := paragraph12 ++ paragraph13
abbrev firstPhrase109 (rank greatPerson difficult : Bool) := if rank then greatPerson else difficult

theorem textualCase (g d : Bool) :
    ((words.drop 6).take 5 = ["דבר", "גדול", "דבריו", "של", "גדול"] ∧
     (words.drop 16).take 5 = ["או", "אינו", "אלא", "דבר", "הקשה"] ∧
     (words.drop 23).take 6 = ["הדבר", "הקשה", "הרי", "דבר", "קשה", "אמור"]) ∧
    (firstPhrase109 true g d ≠ firstPhrase109 false g d ↔ g ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence (g d : Bool) :
    ((words.drop 44).take 5 = ["חד", "לצואה", "בעלמא", "וחד", "לעשייה"] ∧
     (words.drop 58).take 7 = ["מאי", "גדול", "ומאי", "קשה", "שמע", "מינה", "תרתי"]) ∧
    ((firstPhrase109 true g d || d) ≠ d ↔ g = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.TheTwoReadingsOfAGreatMatter
