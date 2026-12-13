import VerifiedTalmud.Catalog
/-! 31b:26–27. The wording appears twice before Elijah is introduced and once in the clause about him. The verbs differ in gender. The first citation is enclosed by the repeated description. The Elijah citation comes after the last occurrence. -/
namespace Talmud.EleazarHannahElijah
open Catalog

def paragraph26 : List String := ["ואמר", "רבי", "אלעזר", "חנה", "הטיחה", "דברים", "כלפי", "מעלה", "שנאמר", "ותתפלל", "על", "ה'", "מלמד", "שהטיחה", "דברים", "כלפי", "מעלה"]
def paragraph27 : List String := ["ואמר", "רבי", "אלעזר", "אליהו", "הטיח", "דברים", "כלפי", "מעלה", "שנאמר", "(מלכים", "א", "יח,", "לז)", "ואתה", "הסבות", "את", "לבם", "אחורנית", "א\"ר", "שמואל", "בר", "רבי", "יצחק", "מנין", "שחזר", "הקב\"ה", "והודה", "לו", "לאליהו"]

def words : List String := paragraph26 ++ paragraph27
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «hannah» then decide ((words.drop 3).take 1 = ["חנה"]) else
  if p = «elijah» then decide ((words.drop 20).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hannah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 3).take 5 = ["חנה", "הטיחה", "דברים", "כלפי", "מעלה"] ∧
     (words.drop 20).take 5 = ["אליהו", "הטיח", "דברים", "כלפי", "מעלה"]) ∧
    (hits.length = 3 ∧ hits[1]?.getD 0 < 20 ∧ hits.getLast?.getD 0 = 20 + 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hannah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 9).take 3 = ["ותתפלל", "על", "ה'"] ∧
     (words.drop 12).take 2 = ["מלמד", "שהטיחה"] ∧
     (words.drop 30).take 5 = ["ואתה", "הסבות", "את", "לבם", "אחורנית"]) ∧
    (hits.headD 0 < 9 ∧ 9 < hits[1]?.getD 0 ∧ hits.getLast?.getD 0 < 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EleazarHannahElijah
