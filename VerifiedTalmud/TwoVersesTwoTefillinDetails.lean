import VerifiedTalmud.Catalog
/-! 35b:8. The two mentions of tefillin fall on opposite sides of the words about seeing God’s back. The first teaching refers to the head and the later report to Moses. The word for head follows the first occurrence. The last occurrence completes the three-word phrase about the knot and ends the passage. -/
namespace Talmud.TwoVersesTwoTefillinDetails
open Catalog

def words : List String := ["(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "ה'", "נקרא", "עליך", "ויראו", "ממך", "תניא", "ר\"א", "הגדול", "אומר", "אלו", "תפילין", "שבראש", "(שמות", "לג,", "כג)", "והסרותי", "את", "כפי", "וראית", "את", "אחורי", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "ר\"ש", "חסידא", "מלמד", "שהראה", "לו", "הקב\"ה", "למשה", "קשר", "של", "תפילין"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 19).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["ר\"א", "הגדול"]) else
  if p = «moses» then decide ((words.drop 42).take 1 = ["למשה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «moses» = true ∧
     (words.drop 18).take 3 = ["אלו", "תפילין", "שבראש"] ∧
     (words.drop 27).take 3 = ["וראית", "את", "אחורי"] ∧
     (words.drop 42).take 4 = ["למשה", "קשר", "של", "תפילין"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 27 ∧ 27 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «moses» = true ∧
     (words.drop 19).take 2 = ["תפילין", "שבראש"] ∧
     (words.drop 43).take 3 = ["קשר", "של", "תפילין"]) ∧
    (hits.headD 0 + 1 = 20 ∧ hits.getLast?.getD 0 = 43 + 2 ∧ hits.getLast?.getD 0 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesTwoTefillinDetails
