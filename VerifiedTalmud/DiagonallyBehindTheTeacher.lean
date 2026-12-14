import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37a:11. The flags mark walking beside the teacher, which is boorish, and walking directly behind him, which is arrogant. He walks a little behind and off to the side, so that he is partly screened by his teacher. Rav Adda, before whom he spoke, is not linked because the name has several bearers. -/
namespace Talmud.DiagonallyBehindTheTeacher
open Catalog

def words : List String := ["תרגומא", "רב", "שמואל", "בר", "פפא", "קמיה", "דרב", "אדא", "כדי", "שיתכסה", "בו", "רבו", "והתניא", "המהלך", "כנגד", "רבו", "הרי", "זה", "בור", "אחורי", "רבו", "הרי", "זה", "מגסי", "הרוח", "דמצדד", "אצדודי"]

abbrev properPosition (besideTeacher directlyBehind : Bool) := !besideTeacher && !directlyBehind
abbrev slightlyCovered (offToTheSide behind : Bool) := offToTheSide && behind

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-pappa» then decide ((words.drop 1).take 4 = ["רב", "שמואל", "בר", "פפא"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-shmuel-b-pappa» = true ∧
     (words.drop 13).take 6 = ["המהלך", "כנגד", "רבו", "הרי", "זה", "בור"] ∧
     (words.drop 19).take 6 = ["אחורי", "רבו", "הרי", "זה", "מגסי", "הרוח"]) ∧
    (properPosition b d = true ↔ b = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-shmuel-b-pappa» = true ∧
     (words.drop 8).take 4 = ["כדי", "שיתכסה", "בו", "רבו"] ∧
     (words.drop 25).take 2 = ["דמצדד", "אצדודי"]) ∧
    (slightlyCovered s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.DiagonallyBehindTheTeacher
