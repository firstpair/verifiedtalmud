import VerifiedTalmud.Catalog
/-! 41a:17. Contrast a stoned ox with one otherwise properly slaughtered and vary whether judgment was completed. Restrict the comparison to these two grounds for the prohibition in the baraita. -/
namespace Talmud.TheAdditionalClauseAboutTheFlesh
open Catalog

def words : List String := ["וזה", "וזה", "חייבין", "מיתה", "כו':", "ת\"ר", "ממשמע", "שנאמר", "(שמות", "כא,", "כח)", "סקל", "יסקל", "השור", "איני", "יודע", "שנבילה", "היא", "ונבילה", "אסורה", "באכילה", "מה", "ת\"ל", "לא", "יאכל", "את", "בשרו", "מגיד", "לך", "הכתוב", "שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"]

abbrev carrion (stoned : Bool) := stoned
abbrev eatingBar (stoned verdict : Bool) := carrion stoned || verdict

theorem textualCase (s v : Bool) :
    ((words.drop 11).take 10 = ["סקל", "יסקל", "השור", "איני", "יודע", "שנבילה", "היא", "ונבילה", "אסורה", "באכילה"]) ∧
    (carrion s = true ∧ eatingBar s v = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence (s v : Bool) :
    ((words.drop 21).take 6 = ["מה", "ת\"ל", "לא", "יאכל", "את", "בשרו"] ∧
     (words.drop 30).take 7 = ["שאם", "שחטו", "לאחר", "שנגמר", "דינו", "אסור", "באכילה"]) ∧
    (eatingBar s v ≠ carrion s ↔ s = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.TheAdditionalClauseAboutTheFlesh
