import VerifiedTalmud.Catalog
/-! 74b:6. The flags record a fertile male and a living female. The statement Rav Yehuda reports from Rav treats their offspring as the danger. Either measure suffices in this model. The text reports that both were taken. -/
namespace Talmud.LeviathanPair
open Catalog

def words : List String := ["(סימן", "כל", "שעה", "ירדן):", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "מה", "שברא", "הקב\"ה", "בעולמו", "זכר", "ונקבה", "בראם", "אף", "לויתן", "נחש", "בריח", "ולויתן", "נחש", "עקלתון", "זכר", "ונקבה", "בראם", "ואלמלי", "נזקקין", "זה", "לזה", "מחריבין", "כל", "העולם", "כולו", "מה", "עשה", "הקב\"ה", "סירס", "את", "הזכר", "והרג", "הנקבה", "ומלחה", "לצדיקים", "לעתיד", "לבא", "שנאמר", "(ישעיהו", "כז,", "א)", "והרג", "את", "התנין", "אשר", "בים"]

abbrev canBreed (maleFertile femaleAlive : Bool) := maleFertile && femaleAlive

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 8 = ["ואלמלי", "נזקקין", "זה", "לזה", "מחריבין", "כל", "העולם", "כולו"]) ∧
    (canBreed true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 5 = ["סירס", "את", "הזכר", "והרג", "הנקבה"]) ∧
    (canBreed m f = false ↔ m = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.LeviathanPair
