import VerifiedTalmud.Catalog
/-! 107b:3–4. A true flag means wind reaches the wound. Without it, a remedy would be applied and the person would live. A true flag marks harm from cold. Bare Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.WindAndCold
open Catalog

def paragraph3 : List String := ["ושמואל", "אמר", "זה", "הרוח", "שמואל", "לטעמיה", "דאמר", "שמואל", "הכל", "ברוח", "ולשמואל", "הא", "איכא", "הרוגי", "מלכות", "הנך", "נמי", "אי", "לאו", "זיקא", "עבדי", "להו", "סמא", "וחיי"]
def paragraph4 : List String := ["ר'", "חנינא", "אמר", "זו", "צינה", "דא\"ר", "חנינא", "הכל", "בידי", "שמים", "חוץ", "מצנים", "פחים", "שנאמר", "(משלי", "כב,", "ה)", "צנים", "פחים", "בדרך", "עקש", "שומר", "נפשו", "ירחק", "מהם"]

def words : List String := paragraph3 ++ paragraph4
abbrev survives (wind : Bool) := !wind
abbrev inHeavensHands (cold : Bool) := !cold

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 25).take 1 = ["חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 17).take 7 = ["אי", "לאו", "זיקא", "עבדי", "להו", "סמא", "וחיי"]) ∧
    (survives w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 31).take 6 = ["הכל", "בידי", "שמים", "חוץ", "מצנים", "פחים"]) ∧
    (inHeavensHands c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WindAndCold
