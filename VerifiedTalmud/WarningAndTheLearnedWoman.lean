import VerifiedTalmud.Catalog
/-! 8b:4–6. The flags select Rabbi Yehuda’s view, mark that he was told he is liable to death, and mark that he was told which death. Rabbi Yosei bar Yehuda exempts a learned person from warning, since the warning only distinguishes the unwitting from the intentional. -/
namespace Talmud.WarningAndTheLearnedWoman
open Catalog

def paragraph4 : List String := ["והאי", "תנא", "הוא", "דתניא", "ושאר", "כל", "חייבי", "מיתות", "שבתורה", "אין", "ממיתין", "אותם", "אלא", "בעדה", "ועדים", "והתראה", "ועד", "שיודיעוהו", "שהוא", "חייב", "מיתה", "בבית", "דין"]
def paragraph5 : List String := ["ר'", "יהודה", "אומר", "עד", "שיודיעוהו", "באיזה", "מיתה", "הוא", "נהרג"]
def paragraph6 : List String := ["רב", "פפא", "אמר", "הכא", "באשה", "חבירה", "עסקינן", "וקמיפלגי", "בפלוגתא", "דרבי", "יוסי", "בר", "יהודה", "ורבנן", "דתניא", "ר'", "יוסי", "בר", "יהודה", "אומר", "חבר", "א\"צ", "התראה", "לפי", "שלא", "ניתנה", "התראה", "אלא", "להבחין", "בין", "שוגג", "למזיד"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev informed (yehudaView toldLiable toldWhichDeath : Bool) : Bool := toldLiable && (!yehudaView || toldWhichDeath)
abbrev executable (yoseView learned warned : Bool) : Bool := warned || (yoseView && learned)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 1 = ["פפא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 42).take 1 = ["יוסי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 28).take 4 = ["באיזה", "מיתה", "הוא", "נהרג"]) ∧
    (informed true true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 55).take 9 = ["לפי", "שלא", "ניתנה", "התראה", "אלא", "להבחין", "בין", "שוגג", "למזיד"]) ∧
    (executable y true false = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WarningAndTheLearnedWoman
