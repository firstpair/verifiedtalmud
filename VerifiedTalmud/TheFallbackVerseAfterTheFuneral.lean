import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:15. After the four-cubit movement, test the river, alternate route and wall in their stated order. When no listed option is available the account describes turning and reciting Zechariah until the group passes. -/
namespace Talmud.TheFallbackVerseAfterTheFuneral
open Catalog

def words : List String := ["ואי", "פגע", "מאי", "תקנתיה", "לינשוף", "מדוכתיה", "ארבע", "אמות", "אי", "איכא", "נהרא", "ליעבריה", "ואי", "איכא", "דרכא", "אחרינא", "ליזיל", "בה", "ואי", "איכא", "גודא", "ליקו", "אחורא", "ואי", "לא", "ליהדר", "אפיה", "ולימא", "(זכריה", "ג,", "ב)", "ויאמר", "ה'", "אל", "השטן", "יגער", "ה'", "בך", "וגו'", "עד", "דחלפי", "מיניה:"]

abbrev route396 (river path wall : Bool) := if river then "cross" else if path then "detour" else if wall then "shelter" else "recite"

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 28).take 1 = ["(זכריה"]) else
  if p = «satan» then decide ((words.drop 34).take 1 = ["השטן"]) else
  false

theorem textualCase (r p w : Bool) :
    (inPassage «zechariah» = true ∧
     inPassage «satan» = true ∧
     (words.drop 8).take 4 = ["אי", "איכא", "נהרא", "ליעבריה"] ∧
     (words.drop 12).take 6 = ["ואי", "איכא", "דרכא", "אחרינא", "ליזיל", "בה"] ∧
     (words.drop 18).take 5 = ["ואי", "איכא", "גודא", "ליקו", "אחורא"]) ∧
    (route396 r p w = "recite" ↔ r = false ∧ p = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> cases w <;> decide

theorem consequence  :
    (inPassage «zechariah» = true ∧
     inPassage «satan» = true ∧
     (words.drop 23).take 5 = ["ואי", "לא", "ליהדר", "אפיה", "ולימא"] ∧
     (words.drop 31).take 7 = ["ויאמר", "ה'", "אל", "השטן", "יגער", "ה'", "בך"] ∧
     (words.drop 39).take 3 = ["עד", "דחלפי", "מיניה:"]) ∧
    (route396 false false false = "recite" ∧ route396 false false true = "shelter") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFallbackVerseAfterTheFuneral
