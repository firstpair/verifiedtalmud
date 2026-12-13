import VerifiedTalmud.Catalog
/-! 55a:12. Reading the consonants of the word for truth gives three letters. Its final letter is the first letter of the spelled-out name tav. The last word of the second interpretation begins with precisely the letter that ends the quoted seal, although the explanations differ. -/
namespace Talmud.ReshLakishAndTheLastLetterOfTruth
open Catalog

def words : List String := ["ור\"ל", "אמר", "תיו", "סוף", "חותמו", "של", "הקב\"ה", "דאמר", "רבי", "חנינא", "חותמו", "של", "הקב\"ה", "אמת", "(אמר)", "ר'", "שמואל", "בר", "נחמני", "אלו", "בני", "אדם", "שקיימו", "את", "התור'", "כולה", "מאלף", "ועד", "תיו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def sealWord := letters (((words.drop 13).take 1).headD "")
def tav := (letters (((words.drop 2).take 1).headD "")).head?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 1 = ["ור\"ל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 1 = ["חנינא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 16).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 2).take 3 = ["תיו", "סוף", "חותמו"] ∧
     (words.drop 10).take 4 = ["חותמו", "של", "הקב\"ה", "אמת"]) ∧
    (sealWord.length = 3 ∧ sealWord.getLast? = tav ∧ sealWord.head? ≠ tav) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 19).take 3 = ["אלו", "בני", "אדם"] ∧
     (words.drop 26).take 3 = ["מאלף", "ועד", "תיו"]) ∧
    ((letters (words.getLast?.getD "")).head? = sealWord.getLast? ∧ sealWord.getLast? ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReshLakishAndTheLastLetterOfTruth
