import VerifiedTalmud.Catalog
/-! 57a:3–4. The first flag marks drinking (false marks other benefit, here sale to gentiles); the second an intended touch. An unintended touch leaves benefit permitted. Rav Kahana, who asked with Rav Asi, has namesakes. His own ruling about the baby, who has no intent, concerned drinking only. -/
namespace Talmud.PalmBranchTouchedTheWine
open Catalog

def paragraph3 : List String := ["ההוא", "עובדא", "דהוה", "בבירם", "דההוא", "עובד", "כוכבים", "דהוה", "קא", "סליק", "בדיקלא", "ואייתי", "לוליב'", "בהדי", "דקא", "נחית", "נגע", "בראשה", "דלוליבא", "בחמרא", "שלא", "בכוונה", "שרייה", "רב", "לזבוניה", "לעובדי", "כוכבים"]
def paragraph4 : List String := ["אמרו", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "והא", "מר", "הוא", "דאמר", "תינוק", "בן", "יומו", "הוא", "עושה", "יין", "נסך", "אמר", "להו", "אימור", "דאמרי", "אנא", "בשתייה", "בהנאה", "מי", "אמרי"]

def words : List String := paragraph3 ++ paragraph4
abbrev allowed (drinking intended : Bool) := !drinking && !intended

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 22).take 3 = ["שרייה", "רב", "לזבוניה"]) else
  if p = «rav-assi» then decide ((words.drop 31).take 3 = ["ורב", "אסי", "לרב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 16).take 6 = ["נגע", "בראשה", "דלוליבא", "בחמרא", "שלא", "בכוונה"]) ∧
    (allowed false false = true ∧ allowed true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 47).take 7 = ["אימור", "דאמרי", "אנא", "בשתייה", "בהנאה", "מי", "אמרי"]) ∧
    (allowed d false = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PalmBranchTouchedTheWine
