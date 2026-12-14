import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94b:4–5. The first flag says the people despised the gentle waters of Shiloah, the second that they rejoiced in Rezin and the son of Remaliah. Both together bring the king of Assyria upon them. They loathed the gentle rule of the house of David and preferred Rezin and Pekah son of Remaliah. Without the preference the punishment is not invited. Rezin is not in the catalog. -/
namespace Talmud.DespisingTheWatersOfShiloah
open Catalog

def paragraph4 : List String := ["א\"ר", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(מלכים", "ב", "יח,", "כה)", "עתה", "המבלעדי", "ה'", "עליתי", "על", "המקום", "הזה", "להשחיתו", "ה'", "אמר", "אלי", "עלה", "אל", "הארץ", "הזאת", "והשחיתה", "מאי", "היא", "דשמע", "לנביא", "דקאמר", "(ישעיהו", "ח,", "ו)", "יען", "כי", "מאס", "העם", "הזה", "את", "מי", "השילוח", "ההולכים", "לאט", "ומשוש", "את", "רצין", "ובן", "רמליהו"]
def paragraph5 : List String := ["אמר", "רב", "יוסף", "אלמלא", "תרגומא", "דהאי", "קרא", "לא", "הוה", "ידענא", "מאי", "קאמר", "חלף", "דקץ", "עמא", "הדין", "במלכותא", "דבית", "דוד", "דמדבר", "להון", "בנייח", "כמי", "שילוחא", "דנגדין", "בנייח", "ואיתרעיאו", "ברצין", "ובר", "רמליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev invited (despisedDavid preferredRezin : Bool) : Bool := despisedDavid && preferredRezin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["יהושע", "בן", "לוי", "מאי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 49).take 4 = ["אמר", "רב", "יוסף", "אלמלא"]) else
  if p = «pekah-b-remaliah» then decide ((words.drop 77).take 2 = ["ובר", "רמליה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «pekah-b-remaliah» = true ∧
     (words.drop 34).take 8 = ["יען", "כי", "מאס", "העם", "הזה", "את", "מי", "השילוח"]) ∧
    (invited true true = true ∧ invited false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «pekah-b-remaliah» = true ∧
     (words.drop 75).take 4 = ["ואיתרעיאו", "ברצין", "ובר", "רמליה"]) ∧
    (invited d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DespisingTheWatersOfShiloah
