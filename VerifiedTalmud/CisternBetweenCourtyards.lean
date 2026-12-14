import VerifiedTalmud.Catalog
/-! 85a:1–2. Add the two distances of four handbreadths. The flag marks the view that one neighbour restricts another through the air. Rav denies it, so Abaye assigns Rav Yehuda’s ruling to Shmuel. -/
namespace Talmud.CisternBetweenCourtyards
open Catalog

def paragraph1 : List String := ["בור", "שבין", "שתי", "חצירות", "מופלגת", "מכותל", "זה", "ארבעה", "ומכותל", "זה", "ארבעה", "זה", "מוציא", "זיז", "כל", "שהוא", "וממלא", "וזה", "מוציא", "זיז", "כל", "שהוא", "וממלא", "ורב", "יהודה", "דידיה", "אמר", "אפילו", "קניא"]
def paragraph2 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "הא", "דרב", "יהודה", "דשמואל", "היא", "דאי", "דרב", "הא", "אמר", "אין", "אדם", "אוסר", "על", "חבירו", "דרך", "אויר"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsLedge (airRestricts : Bool) := airRestricts

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 2 = ["ורב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 2 = ["לרב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 1 = ["דשמואל"]) else
  if p = «rav» then decide ((words.drop 39).take 2 = ["דאי", "דרב"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 7 = ["מופלגת", "מכותל", "זה", "ארבעה", "ומכותל", "זה", "ארבעה"]) ∧
    (a = 4 → b = 4 → a + b = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 7 = ["אין", "אדם", "אוסר", "על", "חבירו", "דרך", "אויר"]) ∧
    (needsLedge r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CisternBetweenCourtyards
