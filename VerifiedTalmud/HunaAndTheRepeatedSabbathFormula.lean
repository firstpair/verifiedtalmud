import VerifiedTalmud.Catalog
/-! 17a:4–5. The full six-word instruction on opening and closing appears twice. The extension to every relevant seven-blessing prayer separates the occurrences. The central placement of the day’s sanctity follows each six-word formula. Huna’s dissent begins immediately after the second complete ten-word instruction. -/
namespace Talmud.HunaAndTheRepeatedSabbathFormula
open Catalog

def paragraph4 : List String := ["ת\"ר", "שבת", "שחל", "להיות", "בר\"ח", "או", "בחולו", "של", "מועד", "ערבית", "ושחרית", "ומנחה", "מתפלל", "שבע", "ואומר", "מעין", "המאורע", "בעבודה", "ואם", "לא", "אמר", "מחזירין", "אותו", "רבי", "אליעזר", "אומר", "בהודאה", "ובמוספין", "מתחיל", "בשל", "שבת", "ומסיים", "בשל", "שבת", "ואומר", "קדושת", "היום", "באמצע"]
def paragraph5 : List String := ["רשב\"ג", "ורבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא", "אומרים", "כל", "מקום", "שהוזקק", "לשבע", "מתחיל", "בשל", "שבת", "ומסיים", "בשל", "שבת", "ואומר", "קדושת", "היום", "באמצע", "אמר", "רב", "הונא", "אין", "הלכה", "כאותו", "הזוג"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 28).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 63).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 40).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 44).take 3 = ["יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 27).take 4 = ["ובמוספין", "מתחיל", "בשל", "שבת"] ∧
     (words.drop 48).take 4 = ["כל", "מקום", "שהוזקק", "לשבע"] ∧
     (words.drop 31).take 3 = ["ומסיים", "בשל", "שבת"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 6 ≤ 48 ∧ 48 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 34).take 4 = ["ואומר", "קדושת", "היום", "באמצע"] ∧
     (words.drop 62).take 7 = ["אמר", "רב", "הונא", "אין", "הלכה", "כאותו", "הזוג"]) ∧
    ((words.drop (hits.headD 0)).take 10 = (words.drop (hits.getLast?.getD 0)).take 10 ∧ hits.getLast?.getD 0 + 10 = 62) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaAndTheRepeatedSabbathFormula
