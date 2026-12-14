import VerifiedTalmud.Catalog
/-! 110a:3. Count the repeated four-word question in the source after removing punctuation and vowel points. Check all three starting offsets, counting words from zero in this paragraph. -/
namespace Talmud.MosesThreeAppeals
open Catalog

def words : List String := ["(שופטים", "יח,", "ג)", "ויסורו", "(שמה", "ויאמר)", "מי", "הביאך", "הלום", "ומה", "אתה", "עושה", "בזה", "ומה", "לך", "פה", "אמרו", "לו", "לאו", "ממשה", "קא", "אתית", "דכתיב", "ביה", "(שמות", "ג,", "ה)", "אל", "תקרב", "הלום", "לאו", "ממשה", "קא", "אתית", "דכתיב", "ביה", "(שמות", "ד,", "ב)", "מה", "זה", "בידך", "לאו", "ממשה", "קא", "אתית", "דכתיב", "ביה", "(דברים", "ה,", "כח)", "ואתה", "פה", "עמוד", "עמדי", "תעשה", "כהן", "לע\"ז"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 18).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 19).take 1 = ["ממשה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 18).take 4 = ["לאו", "ממשה", "קא", "אתית"] ∧
     (words.drop 27).take 3 = ["אל", "תקרב", "הלום"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 39).take 3 = ["מה", "זה", "בידך"] ∧
     (words.drop 51).take 4 = ["ואתה", "פה", "עמוד", "עמדי"]) ∧
    (hits = [18, 30, 42]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesThreeAppeals
