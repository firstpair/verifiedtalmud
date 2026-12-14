import VerifiedTalmud.Catalog
/-! 62a:10. The first flag takes Rabbi Yehuda’s view, the second says the offering is communal. The first Tanna: it grazes until blemished and is sold, because a communal sin offering is not left to die. The leftover goat is left to die, as with an individual’s sin offering whose owner was atoned for by another. -/
namespace Talmud.ExtraGoatAndRabbiYehuda
open Catalog

def words : List String := ["ויאמר", "אם", "של", "שם", "מת", "זה", "שעלה", "עליו", "הגורל", "לשם", "יתקיים", "תחתיו", "ואם", "של", "עזאזל", "מת", "זה", "שעלה", "עליו", "הגורל", "לעזאזל", "יתקיים", "תחתיו", "והשני", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "שאין", "חטאת", "צבור", "מתה", "רבי", "יהודה", "אומר", "תמות"]

abbrev extraGoatDies (yehudaView communal : Bool) : Bool := yehudaView || !communal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 35).take 4 = ["רבי", "יהודה", "אומר", "תמות"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["שאין", "חטאת", "צבור", "מתה"]) ∧
    (extraGoatDies false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 4 = ["רבי", "יהודה", "אומר", "תמות"]) ∧
    (extraGoatDies true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ExtraGoatAndRabbiYehuda
