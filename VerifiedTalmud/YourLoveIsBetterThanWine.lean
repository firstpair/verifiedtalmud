import VerifiedTalmud.Catalog
/-! 29b:8–9. He diverted him to another matter rather than answering. The first flag is that he diverted; the second that he gave the reason. Rabbi Yehoshua is named only in the English and so is not linked. The neighbouring verse, “your ointments have a goodly fragrance”, is masculine. The first flag is that the neighbouring verse governs; the second that the feminine form is assumed. -/
namespace Talmud.YourLoveIsBetterThanWine
open Catalog

def paragraph8 : List String := ["השיאו", "לדבר", "אחר", "אמר", "לו", "ישמעאל", "היאך", "אתה", "קורא", "כי", "טובים", "דודיך", "מיין", "או", "כי", "טובים", "דודיך"]
def paragraph9 : List String := ["אמר", "לו", "כי", "טובים", "דודיך", "אמר", "לו", "אין", "הדבר", "כן", "שהרי", "חבירו", "מלמד", "עליו", "לריח", "שמניך", "טובים:"]

def words : List String := paragraph8 ++ paragraph9
abbrev masculineReading (fragranceVerse feminineForm : Bool) : Bool := fragranceVerse || !feminineForm
abbrev answeredIt (diverted answered : Bool) : Bool := answered && !diverted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["השיאו", "לדבר", "אחר"]) ∧
    (answeredIt true a = false ∧ answeredIt false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 4 = ["שהרי", "חבירו", "מלמד", "עליו"]) ∧
    (masculineReading true f = true ∧ masculineReading false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YourLoveIsBetterThanWine
