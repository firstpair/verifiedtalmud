import VerifiedTalmud.Catalog
/-! 55b:5–6. The first flag says the ruling follows Rabbi Yehuda, the second that a stipulation designated the portion in advance. Rabbi Yehuda does not accept retroactive clarification. One who buys wine from Samaritans on Shabbat eve designates two log he will later separate as teruma and drinks at once; this works only where clarification is accepted. -/
namespace Talmud.RabbiYehudaRejectsBereira
open Catalog

def paragraph5 : List String := ["אלא", "משום", "חטאת", "שמתו", "בעליה", "ודאי", "ונברור", "ארבעה", "זוזי", "ונשדי", "במיא", "והנך", "נישתרו", "רבי", "יהודה", "לית", "ליה", "ברירה"]
def paragraph6 : List String := ["מנא", "לן", "אילימא", "מהא", "דתנן", "הלוקח", "יין", "מבין", "הכותיים", "ערב", "שבת", "עם", "חשכה", "עומד", "ואומר", "שני", "לוגין", "שאני", "עתיד", "להפריש", "הרי", "הן", "תרומה"]

def words : List String := paragraph5 ++ paragraph6
abbrev clarifiedLater (yehudaView stipulated : Bool) : Bool := !yehudaView && stipulated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 5 = ["רבי", "יהודה", "לית", "ליה", "ברירה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["רבי", "יהודה", "לית", "ליה", "ברירה"]) ∧
    (clarifiedLater true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 8 = ["שני", "לוגין", "שאני", "עתיד", "להפריש", "הרי", "הן", "תרומה"]) ∧
    (clarifiedLater false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.RabbiYehudaRejectsBereira
