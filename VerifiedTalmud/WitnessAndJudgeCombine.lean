import VerifiedTalmud.Catalog
/-! 21a:13–15. Count one signatory witness and one ratifying judge. Rami bar Yeḥezkel later rejects the rule reported by his brother. A true flag means the testimony concerns the signature itself. The witness speaks to his signature and the judge to the ratification, so they do not address one matter. -/
namespace Talmud.WitnessAndJudgeCombine
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "עד", "ודיין", "מצטרפין"]
def paragraph14 : List String := ["אמר", "רמי", "בר", "חמא", "כמה", "מעליא", "הא", "שמעתא", "אמר", "רבא", "מאי", "מעליותא", "מאי", "דקא", "מסהיד", "סהדא", "לא", "קא", "מסהיד", "דיינא", "ומאי", "דקא", "מסהיד", "דיינא", "לא", "קא", "מסהיד", "סהדא"]
def paragraph15 : List String := ["אלא", "כי", "אתא", "רמי", "בר", "יחזקאל", "אמר", "לא", "תציתינהו", "להני", "כללי", "דכייל", "יהודה", "אחי", "משמיה", "דשמואל"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev joined (witnessOnSignature judgeOnSignature : Bool) := witnessOnSignature == judgeOnSignature

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rami-b-hama» then decide ((words.drop 9).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["אמר", "רבא"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 39).take 3 = ["רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (w j : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 5).take 3 = ["עד", "ודיין", "מצטרפין"]) ∧
    (w = 1 → j = 1 → w + j = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w j : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 20).take 16 = ["מאי", "דקא", "מסהיד", "סהדא", "לא", "קא", "מסהיד", "דיינא", "ומאי", "דקא", "מסהיד", "דיינא", "לא", "קא", "מסהיד", "סהדא"]) ∧
    (joined true false = false ∧ (joined w j = true ↔ w = j)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases j <;> decide

end Talmud.WitnessAndJudgeCombine
