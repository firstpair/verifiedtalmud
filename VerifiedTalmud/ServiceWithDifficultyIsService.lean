import VerifiedTalmud.Catalog
/-! 110a:2–3. First flag: done with difficulty; second: the act is Temple service (not eating). Service done with difficulty counts; eating with difficulty is gluttonous eating and counts for nothing. First flag: he can serve with difficulty; second: he can eat properly. He can appoint an agent but, unable to eat, the service and hide go to the men of the watch. -/
namespace Talmud.ServiceWithDifficultyIsService
open Catalog

def paragraph2 : List String := ["האי", "זקן", "או", "חולה", "היכי", "דמי", "אי", "דמצי", "עביד", "עבודה", "עבודתה", "ועורה", "נמי", "תיהוי", "דידיה", "ואי", "דלא", "מצי", "עביד", "עבודה", "שליח", "היכי", "משוי"]
def paragraph3 : List String := ["אמר", "רב", "פפא", "שיכול", "לעשות", "על", "ידי", "הדחק", "עבודה", "דכי", "עביד", "ליה", "ע\"י", "הדחק", "עבודה", "היא", "ומשוי", "שליח", "אכילה", "דכי", "אכיל", "על", "ידי", "הדחק", "אכילה", "גסה", "היא", "ואכילה", "גסה", "לאו", "כלום", "הוא", "משום", "הכי", "עבודתה", "ועורה", "לאנשי", "משמר"]

def words : List String := paragraph2 ++ paragraph3
abbrev counts (withDifficulty isService : Bool) : Bool := !withDifficulty || isService
abbrev appointsAgent (canServeHard canEat : Bool) : Bool := canServeHard && !canEat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 24).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 32).take 7 = ["דכי", "עביד", "ליה", "ע\"י", "הדחק", "עבודה", "היא"]) ∧
    (counts true true = true ∧ counts true false = false ∧ counts false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 50).take 5 = ["ואכילה", "גסה", "לאו", "כלום", "הוא"]) ∧
    (appointsAgent true false = true ∧ appointsAgent true true = false ∧ appointsAgent false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ServiceWithDifficultyIsService
