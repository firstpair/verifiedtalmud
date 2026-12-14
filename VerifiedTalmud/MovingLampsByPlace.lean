import VerifiedTalmud.Catalog
/-! 46a:6–7. A true flag marks the place of Rabbi Yehoshua ben Levi, where he moved a lamp, and a false flag the place of Rabbi Yoḥanan. A true flag marks a naphtha lamp and a false flag an oil lamp. Rabba and Rav Yosef permit both. -/
namespace Talmud.MovingLampsByPlace
open Catalog

def paragraph6 : List String := ["רב", "מלכיא", "איקלע", "לבי", "רבי", "שמלאי", "וטילטל", "שרגא", "ואיקפד", "ר'", "שמלאי", "ר'", "יוסי", "גלילאה", "איקלע", "לאתריה", "דר'", "יוסי", "ברבי", "חנינא", "טילטל", "שרגא", "ואיקפד", "ר'", "יוסי", "בר'", "חנינא", "ר'", "אבהו", "כי", "איקלע", "לאתריה", "דר'", "יהושע", "בן", "לוי", "הוה", "מטלטל", "שרגא", "כי", "איקלע", "לאתריה", "דר'", "יוחנן", "לא", "הוה", "מטלטל", "שרגא", "מה", "נפשך", "אי", "כרבי", "יהודה", "סבירא", "ליה", "ליעבד", "כרבי", "יהודה", "אי", "כר'", "שמעון", "סבירא", "ליה", "ליעבד", "כר'", "שמעון", "לעולם", "כר'", "שמעון", "ס\"ל", "ומשום", "כבודו", "דר'", "יוחנן", "הוא", "דלא", "הוה", "עביד"]
def paragraph7 : List String := ["א\"ר", "יהודה", "שרגא", "דמשחא", "שרי", "לטלטולה", "דנפטא", "אסור", "לטלטולה", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "דנפטא", "נמי", "שרי", "לטלטולה", "(דהואיל", "וחזי", "לכסות", "ביה", "מנא)"]

def words : List String := paragraph6 ++ paragraph7
abbrev abbahuMoves (lenientPlace : Bool) := lenientPlace
abbrev yehudaAllows (naphtha : Bool) := !naphtha
abbrev rabbaAllows (_naphtha : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 5).take 1 = ["שמלאי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 17).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 28).take 1 = ["אבהו"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 33).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 87).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 88).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 3 = ["הוה", "מטלטל", "שרגא"] ∧
     (words.drop 44).take 4 = ["לא", "הוה", "מטלטל", "שרגא"]) ∧
    (abbahuMoves a ≠ abbahuMoves b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 84).take 3 = ["דנפטא", "אסור", "לטלטולה"] ∧
     (words.drop 92).take 4 = ["דנפטא", "נמי", "שרי", "לטלטולה"]) ∧
    (yehudaAllows n ≠ rabbaAllows n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MovingLampsByPlace
