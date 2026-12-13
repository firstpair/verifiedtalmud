import VerifiedTalmud.Catalog
/-! 112b:13. One occurrence precedes the question about the time limit, the other follows it. The latter repeats the same four words and supplies no fourth distinct formulation. The night instruction precedes the first occurrence of the lamp instruction. The bathhouse warning with its stated reason comes next, immediately before the question about duration. -/
namespace Talmud.YoseAndTheThreeInstructionsToRabbi
open Catalog

def words : List String := ["שלשה", "דברים", "צוה", "רבי", "יוסי", "בר'", "יהודה", "את", "רבי", "אל", "תצא", "יחידי", "בלילה", "ואל", "תעמוד", "בפני", "הנר", "ערום", "ואל", "תכנס", "למרחץ", "חדש", "שמא", "תפחת", "עד", "כמה", "אריב\"ל", "עד", "י\"ב", "חדש", "ואל", "תעמוד", "בפני", "הנר", "ערום", "דתניא", "העומד", "בפני", "הנר", "ערום", "הוי", "נכפה", "והמשמש", "מטתו", "לאור", "הנר", "הויין", "לו", "בנים", "נכפין"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 7).take 2 = ["את", "רבי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 26).take 1 = ["אריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 3 = ["שלשה", "דברים", "צוה"] ∧
     (words.drop 13).take 5 = ["ואל", "תעמוד", "בפני", "הנר", "ערום"] ∧
     (words.drop 24).take 2 = ["עד", "כמה"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 ≤ 24 ∧ 24 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 4 = ["אל", "תצא", "יחידי", "בלילה"] ∧
     (words.drop 18).take 4 = ["ואל", "תכנס", "למרחץ", "חדש"] ∧
     (words.drop 27).take 3 = ["עד", "י\"ב", "חדש"]) ∧
    (9 < hits.headD 0 ∧ hits.headD 0 < 18 ∧ 18 + 6 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseAndTheThreeInstructionsToRabbi
