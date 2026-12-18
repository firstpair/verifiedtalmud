import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CustodyProceeds
open Catalog

/- SOURCE: Bava Metzia 29b:2–3.
MODELING: Compare Rav Yosef’s provisional broad application of Tarfon to Rahava’s orphan funds with Huna’s condition as cited by Abaye. Distinguish proceeds obtained with effort and bare cash. Do not assign the broader reading to Tarfon himself. -/

def usable (p : Person) (effort untouched : Prop) :=
 p=«rav-yosef-b-chiyya» ∨ (p=«rav-huna» ∧ effort ∧ ¬untouched)
def analogy (p : Person) (untouched : Prop) := p=«rahava» ∧ untouched

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "טרפון", "ביד", "רחבה", "הוה", "ליה", "הנהו", "זוזי", "דיתמי", "אתא", "לקמיה", "דרב", "יוסף", "אמר", "ליה", "מהו", "לאשתמושי", "בגוייהו", "א\"ל", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "טרפון"]
def attribution3 : List String := ["א\"ל", "אביי", "ולאו", "אתמר", "עלה", "א\"ר", "חלבו", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "בדמי", "אבידה", "הואיל", "וטרח", "בה", "אבל", "מעות", "אבידה", "דלא", "טרח", "בהו", "לא", "והני", "כמעות", "אבידה", "דמו", "א\"ל", "זיל", "לא", "שבקו", "לי", "דאשרי", "לך:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 0).take 9 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "טרפון", "ביד"]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 4).take 5 = ["שמואל", "הלכה", "כר'", "טרפון", "ביד"]) else
  if p = «rabbi-tarfon» then decide ((attribution2.drop 7).take 2 = ["טרפון", "ביד"]) else
  if p = «abaye» then decide ((attribution3.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-helbo» then decide ((attribution3.drop 6).take 1 = ["חלבו"]) else
  false

theorem blocked (a b : Prop) (h : analogy «rahava» b) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-helbo» = true) ∧
    (usable «rav-yosef-b-chiyya» a b ∧ ¬usable «rav-huna» a b) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-huna» ≠ «rav-yosef-b-chiyya» := by decide
  unfold usable analogy at *; grind

theorem common (a b : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-tarfon» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-helbo» = true) ∧
    (usable «rav-yosef-b-chiyya» a b ∧ usable «rav-huna» a b ↔ a ∧ ¬analogy «rahava» b) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-huna» ≠ «rav-yosef-b-chiyya» := by decide
  unfold usable analogy; grind

end Talmud.CustodyProceeds
