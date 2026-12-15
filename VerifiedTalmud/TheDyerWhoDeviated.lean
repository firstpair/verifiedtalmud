import VerifiedTalmud.Catalog
/-! 117b:4–6. Perhaps only because he deviated, and whoever deviates has the lower hand. The first flag marks deviation, the second that the result is worth more; a deviator loses either way. It is an asmakhta, and Rabbi Yehuda holds that an asmakhta does not effect acquisition. Flags: an asmakhta; Rabbi Yehuda’s view. -/
namespace Talmud.TheDyerWhoDeviated
open Catalog

def paragraph4 : List String := ["אמאי", "דלמא", "עד", "כאן", "לא", "קאמר", "רבי", "יהודה", "הכא", "אלא", "משום", "דאיכא", "שחרוריתא"]
def paragraph5 : List String := ["אי", "נמי", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "משום", "דקא", "משנה", "והתנן", "כל", "המשנה", "ידו", "על", "התחתונה"]
def paragraph6 : List String := ["ומי", "שפרע", "מקצת", "חובו", "נמי", "הוי", "אסמכתא", "ושמעינן", "ליה", "לר'", "יהודה", "דאמר", "לא", "קני"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev deviatorLoses (deviated improved : Bool) : Bool := deviated
abbrev acquires (asmakhta yehudaView : Bool) : Bool := !(asmakhta && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["רבי", "יהודה", "הכא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["כל", "המשנה", "ידו", "על", "התחתונה"]) ∧
    (deviatorLoses true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 7 = ["ושמעינן", "ליה", "לר'", "יהודה", "דאמר", "לא", "קני"]) ∧
    (acquires true true = false ∧ acquires false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDyerWhoDeviated
