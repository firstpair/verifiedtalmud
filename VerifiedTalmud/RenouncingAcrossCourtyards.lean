import VerifiedTalmud.Catalog
/-! 66b:2–3. The flags mark renouncing within one courtyard and renouncing in a ruin. Abaye reminds Rav Yosef that he taught this as well. -/
namespace Talmud.RenouncingAcrossCourtyards
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתא", "אמר", "ליה", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "ניהלן", "דאמר", "שמואל", "אין", "ביטול", "רשות", "מחצר", "לחצר"]
def paragraph3 : List String := ["ואין", "ביטול", "רשות", "בחורבה"]

def words : List String := paragraph2 ++ paragraph3
abbrev renounce (sameCourtyard ruin : Bool) := sameCourtyard && !ruin

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["אין", "ביטול", "רשות", "מחצר", "לחצר"]) ∧
    (renounce c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 4 = ["ואין", "ביטול", "רשות", "בחורבה"]) ∧
    (renounce true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RenouncingAcrossCourtyards
