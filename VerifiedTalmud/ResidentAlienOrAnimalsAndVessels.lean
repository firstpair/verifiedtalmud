import VerifiedTalmud.Catalog
/-! 111b:4. The first flag marks the first tanna, the second a difficulty about a resident alien; for the first tanna the difficulty is the resident alien. For Rabbi Yosei the difficulty is animals and vessels, not the resident alien. -/
namespace Talmud.ResidentAlienOrAnimalsAndVessels
open Catalog

def words : List String := ["מני", "אי", "תנא", "קמא", "דמאחיך", "קשיא", "גר", "תושב", "אי", "רבי", "יוסי", "קשיא", "בהמה", "וכלים"]

abbrev problemFor (firstTanna aboutResidentAlien : Bool) : Bool := firstTanna == aboutResidentAlien

def precedingOpinion : List String := ["מכאן", "אמרו", "אחד", "שכר", "אדם", "ואחד", "שכר", "בהמה", "ואחד", "שכר", "כלים", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ויש", "בהן", "משום", "בל", "תלין", "פעולת", "שכיר", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "גר", "תושב", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ואין", "בו", "משום", "לא", "תלין", "בהמה", "וכלים", "אין", "בהן", "אלא", "משום", "בל", "תעשק", "בלבד"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide (
    (words.drop 9).take 2 = (precedingOpinion.drop 24).take 2 ∧
    (precedingOpinion.drop 24).take 4 = ["רבי","יוסי","ברבי","יהודה"] ∧
    words.drop 12 = (precedingOpinion.drop 42).take 2) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 1).take 7 = ["אי", "תנא", "קמא", "דמאחיך", "קשיא", "גר", "תושב"]) ∧
    (problemFor true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 6 = ["אי", "רבי", "יוסי", "קשיא", "בהמה", "וכלים"]) ∧
    (problemFor false r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ResidentAlienOrAnimalsAndVessels
