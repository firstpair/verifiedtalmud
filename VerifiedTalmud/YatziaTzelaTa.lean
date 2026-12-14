import VerifiedTalmud.Catalog
/-! 61a:2–3. If the gallery is an attic and is not sold, all the more a windowed annex; if it is the annex, an attic is sold. The first flag is the attic reading; the second that the item is an attic. The Sanctuary wall six cubits, the cell six, and the cell’s wall five: seventeen cubits together, as Rav Yosef cites for the cell (ta), one of the gallery’s three names. -/
namespace Talmud.YatziaTzelaTa
open Catalog

def paragraph2 : List String := ["גמ׳", "מאי", "יציע", "הכא", "תרגימו", "אפתא", "רב", "יוסף", "אמר", "בדקא", "חלילה", "למאן", "דאמר", "אפתא", "לא", "מזדבנא", "כ\"ש", "בדקא", "חלילה", "לא", "מזדבנא", "למ\"ד", "בדקא", "חלילה", "אבל", "אפתא", "מזדבנא"]
def paragraph3 : List String := ["תאני", "רב", "יוסף", "שלש", "שמות", "יש", "לו", "יציע", "צלע", "תא", "יציע", "דכתיב", "(מלכים", "א", "ו,", "ו)", "היציע", "התחתונה", "חמש", "באמה", "רחבה", "צלע", "דכתיב", "(יחזקאל", "מא,", "ו)", "והצלעות", "צלע", "אל", "צלע", "שלש", "ושלשים", "פעמים", "תא", "דכתיב", "(יחזקאל", "מ,", "ז)", "והתא", "קנה", "אחד", "אורך", "וקנה", "אחד", "רחב", "ובין", "התאים", "חמש", "אמות", "ואי", "בעית", "אימא", "מהכא", "כותל", "ההיכל", "שש", "והתא", "שש", "כותל", "התא", "חמש"]

def words : List String := paragraph2 ++ paragraph3
abbrev excluded (atticReading itemIsAttic : Bool) := atticReading || !itemIsAttic
abbrev wallsAndCell (sanctuaryWall cell cellWall : Nat) : Nat := sanctuaryWall + cell + cellWall

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 27).take 3 = ["תאני", "רב", "יוסף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 10 = ["למאן", "דאמר", "אפתא", "לא", "מזדבנא", "כ\"ש", "בדקא", "חלילה", "לא", "מזדבנא"]) ∧
    (excluded true i = true ∧ excluded false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 80).take 8 = ["כותל", "ההיכל", "שש", "והתא", "שש", "כותל", "התא", "חמש"]) ∧
    (wallsAndCell 6 6 5 = 17) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YatziaTzelaTa
