import VerifiedTalmud.Catalog
/-! 52b:6–8. Only by a change made by action, not by thought; under the anonymous mishna any change suffices (third flag false). He holds with Rabbi Yehuda (the Tanna, ben Ilai) that only a change that spoils the vessel counts, not one that repairs it; Rav Yosef’s alternative is the other reading. -/
namespace Talmud.RepairIsNotAChange
open Catalog

def paragraph6 : List String := ["לימא", "ר'", "אמי", "כרב", "יוסף", "סבירא", "ליה", "דאי", "כר'", "יצחק", "(נפחא)", "דאמר", "בבאין", "מנוי", "אדם", "לנוי", "בהמה", "כיון", "דריתכן", "עבד", "בהו", "מעשה", "ופרחה", "לה", "טומאה", "מינייהו"]
def paragraph7 : List String := ["דתנן", "כל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה", "ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה"]
def paragraph8 : List String := ["סבר", "לה", "כרבי", "יהודה", "דאמר", "מעשה", "לתקן", "לאו", "מעשה", "הוא", "דתניא", "ר'", "יהודה", "אומר", "לא", "אמר", "שינוי", "מעשה", "לתקן", "אלא", "לקלקל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev leaves (changed spoils yehudaView : Bool) : Bool := changed && (spoils || !yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 8).take 3 = ["כר'", "יצחק", "(נפחא)"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["כרב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 50).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (c s y : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 6 = ["ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה"]) ∧
    (leaves c s false = c ∧ leaves false s y = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 53).take 7 = ["לא", "אמר", "שינוי", "מעשה", "לתקן", "אלא", "לקלקל"]) ∧
    (leaves true false true = false ∧ leaves true true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RepairIsNotAChange
