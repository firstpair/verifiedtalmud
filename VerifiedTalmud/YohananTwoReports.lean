import VerifiedTalmud.Catalog
/-! 63b:9. Count the repeated introduction to speech addressed to him. Use the order of the words only. No cause of either reaction is assumed. -/
namespace Talmud.YohananTwoReports
open Catalog

def words : List String := ["במתניתא", "תנא", "אלו", "אנשי", "ברבריא", "ואנשי", "מרטנאי", "שמהלכין", "ערומים", "בשוק", "שאין", "לך", "משוקץ", "ומתועב", "לפני", "המקום", "יותר", "ממי", "שמהלך", "בשוק", "ערום", "רבי", "יוחנן", "אמר", "אלו", "חברים", "אמרו", "ליה", "לר'", "יוחנן", "אתו", "חברי", "לבבל", "שגא", "נפל", "אמרו", "ליה", "מקבלי", "שוחדא", "תריץ", "יתיב"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 26).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 7 = ["אמרו", "ליה", "לר'", "יוחנן", "אתו", "חברי", "לבבל"] ∧
     (words.drop 35).take 4 = ["אמרו", "ליה", "מקבלי", "שוחדא"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 2 = ["שגא", "נפל"] ∧
     (words.drop 39).take 2 = ["תריץ", "יתיב"]) ∧
    (hits.headD 0 < 33 ∧ 33 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananTwoReports
