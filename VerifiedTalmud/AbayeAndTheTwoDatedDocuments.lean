import VerifiedTalmud.Catalog
/-! 18a:5. Assume the two documents are measured against a common waiting period. If only the first satisfies it today, its date must be earlier. For a positive waiting period an earlier document admits a separating date on or after the second date. Choose the later of the second date and the first deadline. -/
namespace Talmud.AbayeAndTheTwoDatedDocuments
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "נתן", "בר", "הושעיא", "לשמואל", "יאמרו", "שתי", "נשים", "בחצר", "אחת", "זו", "אסורה", "וזו", "מותרת", "אמר", "ליה", "אביי", "זו", "זמן", "גיטה", "מוכיח", "עליה", "וזו", "זמן", "גיטה", "מוכיח", "עליה"]

abbrev elapsed (today date term : Nat) := date + term ≤ today

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["לשמואל"]) else
  false

theorem textualCase (t a b n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["שתי", "נשים", "בחצר", "אחת"] ∧
     (words.drop 12).take 4 = ["זו", "אסורה", "וזו", "מותרת"] ∧
     (words.drop 20).take 4 = ["זמן", "גיטה", "מוכיח", "עליה"]) ∧
    (elapsed t a n → ¬ elapsed t b n → a < b) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (a b n : Nat) (hab : a < b) (hn : 0 < n) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["זו", "זמן", "גיטה", "מוכיח", "עליה"] ∧
     (words.drop 24).take 5 = ["וזו", "זמן", "גיטה", "מוכיח", "עליה"]) ∧
    (∃ t, b ≤ t ∧ elapsed t a n ∧ ¬ elapsed t b n) := by
  refine ⟨by decide, ?_⟩
  refine ⟨max b (a+n), ?_⟩; unfold elapsed; omega

end Talmud.AbayeAndTheTwoDatedDocuments
