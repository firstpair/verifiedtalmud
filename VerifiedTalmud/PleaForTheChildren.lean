import VerifiedTalmud.Catalog
/-! 53b:6–7. The flags mark sin by inadvertence and sin by a minority only. The plea is voiced in the story as the patriarch’s, who is not named in these paragraphs. The verses cited in reply deny each ground. -/
namespace Talmud.PleaForTheChildren
open Catalog

def paragraph6 : List String := ["אמר", "לו", "על", "עיסקי", "בני", "באתי", "אמר", "לו", "בניך", "חטאו", "וגלו", "אמר", "לו", "שמא", "בשוגג", "חטאו", "אמר", "לו", "(ירמיהו", "יא,", "טו)", "עשותה", "המזימתה", "אמר", "לו", "שמא", "מיעוטן", "חטאו", "אמר", "לו", "הרבים"]
def paragraph7 : List String := ["היה", "לך", "לזכור", "ברית", "מילה", "אמר", "לו", "(ירמיהו", "יא,", "טו)", "ובשר", "קודש", "יעברו", "מעליך", "אמר", "לו", "שמא", "אם", "המתנת", "להם", "היו", "חוזרין", "בתשובה", "אמר", "לו", "(ירמיהו", "יא,", "טו)", "כי", "רעתיכי", "אז", "תעלוזי"]

def words : List String := paragraph6 ++ paragraph7
abbrev excused (inadvertent : Bool) (minority : Bool) := inadvertent || minority

theorem textualCase (a b : Bool) :
    ((words.drop 13).take 3 = ["שמא", "בשוגג", "חטאו"] ∧
     (words.drop 25).take 3 = ["שמא", "מיעוטן", "חטאו"]) ∧
    (excused a b = true ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 47).take 7 = ["שמא", "אם", "המתנת", "להם", "היו", "חוזרין", "בתשובה"]) ∧
    (excused false false = false ∧ (excused a false = a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PleaForTheChildren
