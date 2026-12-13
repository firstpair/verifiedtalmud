import VerifiedTalmud.Catalog
/-! 130b:9. Model reclassification as a transfer from one count to another. If only existing courtyards are reclassified, the combined number of units is unchanged, and no courtyard remains precisely when all are transferred. Leave the numerical threshold unspecified because the quoted paragraph breaks off before stating it. A previously adequate count falls short exactly when more than the initial surplus is reclassified, for any positive minimum. -/
namespace Talmud.RabbahAndTheReclassifiedCourtyards
open Catalog

def words : List String := ["אמר", "ליה", "רב", "חנינא", "חוזאה", "לרבה", "מאי", "שנא", "כי", "עירבו", "חצירות", "עם", "בתים", "דניתקו", "חצירות", "ונעשו", "בתים", "ורב", "לטעמיה", "דאמר", "רב", "אין", "המבוי", "ניתר", "בלחי", "וקורה", "עד", "שיהו"]

def yards (original merged : Nat) := original-merged

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["לרבה"]) else
  if p = «rav» then decide ((words.drop 19).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (c h m : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["כי", "עירבו", "חצירות", "עם", "בתים"] ∧
     (words.drop 13).take 4 = ["דניתקו", "חצירות", "ונעשו", "בתים"]) ∧
    (m ≤ c → yards c m + (h+m) = c+h ∧ (yards c m = 0 ↔ c = m)) := by
  refine ⟨by decide, ?_⟩
  unfold yards
  omega

theorem consequence (k c m : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 4 = ["דניתקו", "חצירות", "ונעשו", "בתים"] ∧
     (words.drop 21).take 7 = ["אין", "המבוי", "ניתר", "בלחי", "וקורה", "עד", "שיהו"]) ∧
    (0 < k → k ≤ c → (yards c m < k ↔ c-k < m)) := by
  refine ⟨by decide, ?_⟩
  unfold yards
  omega

end Talmud.RabbahAndTheReclassifiedCourtyards
