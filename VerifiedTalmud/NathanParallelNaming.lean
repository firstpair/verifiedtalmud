import VerifiedTalmud.Catalog
/-! 47b:4–5. A full scan of the two reports finds the same seven-word naming formula exactly twice. The initial descriptions differ, but both reports end at precisely the final word of the naming formula. -/
namespace Talmud.NathanParallelNaming
open Catalog

def paragraph4 : List String := ["ירוקה", "כשרה", "מדרבי", "נתן", "אדומה", "כשרה", "מדרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "פעם", "אחת", "הלכתי", "לכרכי", "הים", "באתה", "אשה", "אחת", "לפני", "שמלה", "בנה", "ראשון", "ומת", "שני", "ומת", "שלישי", "הביאתו", "לפני", "ראיתיו", "שהיה", "אדום", "אמרתי", "לה", "בתי", "המתיני", "לו", "עד", "שיבלע", "בו", "דמו", "המתינה", "לו", "ומלה", "אותו", "וחיה", "והיו", "קורין", "אותו", "נתן", "הבבלי", "על", "שמי"]
def paragraph5 : List String := ["ושוב", "פעם", "אחת", "הלכתי", "למדינת", "קפוטקיא", "באתה", "אשה", "לפני", "שמלה", "בנה", "ראשון", "ומת", "שני", "ומת", "שלישי", "הביאתו", "לפני", "ראיתיו", "שהיה", "ירוק", "הצצתי", "בו", "ולא", "היה", "בו", "דם", "ברית", "אמרתי", "לה", "בתי", "המתיני", "לו", "עד", "שיפול", "בו", "דמו", "המתינה", "לו", "ומלה", "אותו", "וחיה", "והיו", "קורין", "אותו", "נתן", "הבבלי", "על", "שמי"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 47).take 7).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 9).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 15).take 2 = ["לכרכי", "הים"] ∧
     (words.drop 58).take 2 = ["למדינת", "קפוטקיא"] ∧
     (words.drop 50).take 4 = ["נתן", "הבבלי", "על", "שמי"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < paragraph4.length ∧ paragraph4.length ≤ hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 30).take 3 = ["ראיתיו", "שהיה", "אדום"] ∧
     (words.drop 72).take 3 = ["ראיתיו", "שהיה", "ירוק"] ∧
     (words.drop 47).take 3 = ["והיו", "קורין", "אותו"]) ∧
    (hits.headD 0 + formula.length = paragraph4.length ∧ hits.getLast?.getD 0 + formula.length = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NathanParallelNaming
