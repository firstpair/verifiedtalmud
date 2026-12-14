import VerifiedTalmud.Catalog
/-! 13b:6–7. The two flags mark a word with lamed at its start and a word with he at its end. Rav’s statement gives the source Beit Shammai use instead. The rule about the suffix is what the model keeps. -/
namespace Talmud.HeInPlaceOfLamed
open Catalog

def paragraph6 : List String := ["דתניא", "ר'", "נחמיה", "אומר", "כל", "תיבה", "שצריכה", "למ\"ד", "בתחלתה", "הטיל", "לה", "הכתוב", "ה\"א", "בסופה", "ותנא", "דבי", "ר'", "ישמעאל", "כגון", "אלים", "(שמות", "טו,", "כז)", "אלימה", "מחנים", "(שמואל", "ב", "יז,", "כד)", "מחנימה", "מצרים", "(בראשית", "יב,", "י)", "מצרימה", "(במדבר", "לג,", "מו)", "דבלתימה", "(יחזקאל", "ח,", "ג)", "ירושלימה", "(דברי", "הימים", "א", "ה,", "ט)", "מדברה"]
def paragraph7 : List String := ["ובית", "שמאי", "דרב", "יהודה", "אמר", "רב", "מנא", "להו", "מלאיש", "זר", "נפקא"]

def words : List String := paragraph6 ++ paragraph7
abbrev sameSense (lamedFirst heLast : Bool) := lamedFirst || heLast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 2).take 1 = ["נחמיה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 1 = ["ישמעאל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 52).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 53).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 10 = ["כל", "תיבה", "שצריכה", "למ\"ד", "בתחלתה", "הטיל", "לה", "הכתוב", "ה\"א", "בסופה"]) ∧
    (sameSense true false = sameSense false true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l h : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 57).take 3 = ["מלאיש", "זר", "נפקא"]) ∧
    (sameSense l h = false ↔ l = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

end Talmud.HeInPlaceOfLamed
