import VerifiedTalmud.Catalog
/-! 74b:3. The first coordinate indicates applicability of the nerve rule, the second the prohibition of fat. Use only the two speakers in the living nine-month case. Within the restricted pair, the answer to the second question suffices to recover the attribution. -/
namespace Talmud.MeirFetalPair
open Catalog

def words : List String := ["חלבו", "דמאי", "אילימא", "חלבו", "דשליל", "מפלג", "פליגי", "דתניא", "גיד", "הנשה", "נוהג", "בשליל", "וחלבו", "אסור", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "אינו", "נוהג", "בשליל", "וחלבו", "מותר", "וא\"ר", "אלעזר", "א\"ר", "אושעיא", "מחלוקת", "בבן", "ט'", "חי", "והלך", "ר\"מ", "לשיטתו", "ור'", "יהודה", "לשיטתו"]

def ruling (p : Person) := if p = «rabbi-meir» then (true,true) else (false,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 1 = ["יהודה"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["גיד", "הנשה", "נוהג", "בשליל", "וחלבו", "אסור"] ∧
     (words.drop 19).take 5 = ["אינו", "נוהג", "בשליל", "וחלבו", "מותר"]) ∧
    ((p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») → (ruling p).1 = (ruling p).2) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> decide

theorem consequence (p q : Person) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 4 = ["מחלוקת", "בבן", "ט'", "חי"] ∧
     (words.drop 32).take 3 = ["והלך", "ר\"מ", "לשיטתו"]) ∧
    ((p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») → (q = «rabbi-meir» ∨ q = «rabbi-yehudah-b-ilai») → ((ruling p).2 = (ruling q).2 ↔ p = q)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) (rfl | rfl) <;> decide

end Talmud.MeirFetalPair
