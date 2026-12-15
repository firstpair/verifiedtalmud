import VerifiedTalmud.Catalog
/-! 20a:17–18. Begin with the consequence of trading in Sabbatical produce. The two flags denote successive failures to respond. Model the stages of the teaching without predicting events for any individual. -/
namespace Talmud.ProgressiveSalesAfterSabbaticalTrade
open Catalog

def paragraph17 : List String := ["אדם", "נושא", "ונותן", "בפירות", "שביעית", "לסוף", "מוכר", "את", "מטלטליו", "שנאמר", "(ויקרא", "כה,", "יג)", "בשנת", "היובל", "תשובו", "איש", "אל", "אחוזתו", "וסמיך", "ליה", "וכי", "תמכרו", "ממכר", "לעמיתך", "או", "קנה", "מיד", "עמיתך", "דבר", "הנקנה", "מיד", "ליד"]
def paragraph18 : List String := ["לא", "הרגיש", "לסוף", "מוכר", "את", "שדותיו", "שנאמר", "(ויקרא", "כה,", "כה)", "כי", "ימוך", "אחיך", "ומכר", "מאחוזתו", "לא", "באת", "לידו", "עד", "שמוכר", "את", "ביתו", "שנאמר", "(ויקרא", "כה,", "כט)", "כי", "ימכור", "בית", "מושב", "עיר", "חומה"]

def words : List String := paragraph17 ++ paragraph18
abbrev sales (first second : Bool) := ["מטלטליו"] ++ (if first then ["שדותיו"] else []) ++ (if first && second then ["ביתו"] else [])

theorem textualCase (a b : Bool) :
    ((words.drop 5).take 4 = ["לסוף", "מוכר", "את", "מטלטליו"] ∧
     (words.drop 33).take 6 = ["לא", "הרגיש", "לסוף", "מוכר", "את", "שדותיו"]) ∧
    ("מטלטליו" ∈ sales a b ∧ ("שדותיו" ∈ sales a b ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 48).take 7 = ["לא", "באת", "לידו", "עד", "שמוכר", "את", "ביתו"]) ∧
    ("ביתו" ∈ sales a b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProgressiveSalesAfterSabbaticalTrade
