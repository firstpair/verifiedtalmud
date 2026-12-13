import VerifiedTalmud.Catalog
/-! 34a:14. The first two occurrences are adjacent. The third is followed by a qualification and comes after the citation of the verb for writing. The preposition recurs unchanged, while the last noun gains a definite article. The completed-writing clause precedes the final phrase. -/
namespace Talmud.AhaAndAshiOnTheOrderOfWriting
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "רחמנא", "אמר", "על", "מזוזות", "ואת", "אמרת", "נילף", "כתיבה", "כתיבה", "אמר", "קרא", "(דברים", "ו,", "ט)", "וכתבתם", "כתיבה", "תמה", "והדר", "על", "המזוזות"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 15).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["רחמנא", "אמר", "על", "מזוזות"] ∧
     (words.drop 14).take 3 = ["נילף", "כתיבה", "כתיבה"] ∧
     (words.drop 22).take 3 = ["וכתבתם", "כתיבה", "תמה"]) ∧
    (hits.length = 3 ∧ hits[1]? = some (hits.headD 0 + 1) ∧ hits.getLast? = some (22 + 1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 5 = ["כתיבה", "תמה", "והדר", "על", "המזוזות"] ∧
     (words.drop 10).take 2 = ["על", "מזוזות"]) ∧
    (let x := (words.drop 10).take 2; let y := (words.drop 26).take 2; x.head? = y.head? ∧ letters (x.getLast?.getD "") = (letters (y.getLast?.getD "")).tail ∧ 23 + 3 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaAndAshiOnTheOrderOfWriting
