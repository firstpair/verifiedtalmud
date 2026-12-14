import VerifiedTalmud.Catalog
/-! 24b:9. Two separate questions are settled, keeping the find and trusting the slaughter. Each follows a different authority. A true flag selects Rabbi Ḥananya, who permits. A false flag selects Rabbi Yehuda, who forbids. -/
namespace Talmud.SlaughteredKidFound
open Catalog

def words : List String := ["ר'", "חנינא", "מצא", "גדי", "שחוט", "בין", "טבריא", "לציפורי", "והתירוהו", "לו", "אמר", "רבי", "אמי", "התירוהו", "לו", "משום", "מציאה", "כר\"ש", "בן", "אלעזר", "משום", "שחיטה", "כרבי", "חנניא", "בנו", "של", "רבי", "יוסי", "הגלילי", "דתניא", "הרי", "שאבדו", "לו", "גדייו", "ותרנגוליו", "והלך", "ומצאן", "שחוטין", "ר'", "יהודה", "אוסר", "ורבי", "חנניא", "בנו", "של", "רבי", "יוסי", "הגלילי", "מתיר"]

abbrev permitted (find slaughter : Bool) := find && slaughter
abbrev rulings (hananya : Bool) := hananya

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 12).take 1 = ["אמי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["יהודה", "אוסר"]) else
  if p = «rabbi-hananya-b-rabbi-yosei-hagelili» then decide ((words.drop 23).take 6 = ["חנניא", "בנו", "של", "רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 27).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 2 = ["משום", "מציאה"] ∧
     (words.drop 20).take 9 = ["משום", "שחיטה", "כרבי", "חנניא", "בנו", "של", "רבי", "יוסי", "הגלילי"]) ∧
    (permitted f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 35).take 3 = ["והלך", "ומצאן", "שחוטין"]) ∧
    (rulings a ≠ rulings b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SlaughteredKidFound
