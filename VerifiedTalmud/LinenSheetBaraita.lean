import VerifiedTalmud.Catalog
/-! 31b:9. One after undressing and one after dressing, as the baraita lists them. He accepts the baraita if it is taught. -/
namespace Talmud.LinenSheetBaraita
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרב", "פפא", "ומי", "מצית", "אמרת", "הכי", "והתניא", "פרסו", "סדין", "של", "בוץ", "בינו", "לבין", "העם", "פשט", "וירד", "וטבל", "עלה", "ונסתפג", "הביאו", "לו", "בגדי", "זהב", "ולבש", "וקידש", "ידיו", "ורגליו", "רבי", "מאיר", "אומר", "פשט", "וקידש", "ידיו", "ורגליו", "וירד", "וטבל", "עלה", "ונסתפג", "הביאו", "לו", "בגדי", "זהב", "ולבש", "וקידש", "ידיו", "ורגליו", "אמר", "להו", "אי", "תניא", "תניא"]

abbrev readingStands (baraitaTaught : Bool) := !baraitaTaught

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["לרב", "פפא"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (u d : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 4 = ["ולבש", "וקידש", "ידיו", "ורגליו"]) ∧
    (u = 1 → d = 1 → u + d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 51).take 3 = ["אי", "תניא", "תניא"]) ∧
    (readingStands t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LinenSheetBaraita
