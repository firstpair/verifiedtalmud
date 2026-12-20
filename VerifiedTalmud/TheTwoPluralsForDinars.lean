import VerifiedTalmud.Catalog
/-! 166a:1, 166a:3–4, 166a:5. Rabbi Elazar’s preceding answer stipulates coinage. Apply only the passage’s exclusion of small gold coins, leaving bullion outside the model. Represent the minimum plural as two units. In his reading dinarei denotes gold and dinarin silver. Use a common scale on which gold is worth more. Take Rabban Shimon ben Gamliel’s later account of bird offerings as evidence for the lexical distinction. At equal counts, a strict decline entails unequal unit values. -/
namespace Talmud.TheTwoPluralsForDinars
open Catalog

def paragraph1 : List String := ["ואימא", "פריטי", "פריטי", "דדהבא", "לא", "עבדי", "אינשי"]
def paragraph3 : List String := ["(רישא", "דקתני", "כסף", "בדינרין", "אין", "פחות", "משני", "דינרין", "זהב", "כסף", "אמאי", "אימא", "כספא", "נסכא", "בתרי", "דינרי", "כספא", "קאמר)"]
def paragraph4 : List String := ["א\"ר", "אשי", "רישא", "דכתב", "דינרי", "סיפא", "דכתב", "דינרין"]
def paragraph5 : List String := ["ומנא", "תימרא", "דשאני", "בין", "דינרי", "לדינרין"]
def context165bp22 : List String := ["אמר", "מר", "דהב", "אין", "פחות", "מדינר", "דהב", "אימא", "נסכא", "אמר", "רבי", "אלעזר", "דכתב", "מטבע"]
def context166ap7 : List String := ["מעשה", "ועמדו", "קינים", "בירושלים", "בדינרי", "זהב", "אמר", "רבן", "שמעון", "בן", "גמליאל", "המעון", "הזה", "אם", "אלין", "הלילה", "עד", "שיהו", "בדינרין", "נכנס", "לבית", "דין", "ולימד", "האשה", "שהיו", "עליה", "חמש", "לידות", "ודאות", "חמש", "זיבות", "ודאות", "מביאה", "קרבן", "אחד", "ואוכלת", "בזבחים", "ואין", "השאר", "עליה", "חובה"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5

def pairValue (dinarei : Bool) (gold silver : Nat) := 2 * (if dinarei then gold else silver)
def possibleCoin (small gold : Bool) := !(small && gold)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context165bp22.drop 9).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 2 = ["א\"ר", "אשי"]) else
  if p = «rabban-shimon-b-gamliel» then decide ((context166ap7.drop 6).take 5 = ["אמר", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem smallCoins (small : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["ואימא", "פריטי", "פריטי", "דדהבא", "לא", "עבדי", "אינשי"]) ∧
    (possibleCoin small true = !small ∧ possibleCoin false true = true) := by
  refine ⟨by decide, ?_⟩
  cases small <;> decide

theorem differentUnits (g s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 9 = ["כסף", "אמאי", "אימא", "כספא", "נסכא", "בתרי", "דינרי", "כספא", "קאמר)"] ∧
     (words.drop 27).take 6 = ["רישא", "דכתב", "דינרי", "סיפא", "דכתב", "דינרין"]) ∧
    (s < g → pairValue false g s < pairValue true g s ∧ pairValue true g s - pairValue false g s = 2*(g-s)) := by
  refine ⟨by decide, ?_⟩
  simp [pairValue] <;> omega

theorem evidence (g s : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 33).take 6 = ["ומנא", "תימרא", "דשאני", "בין", "דינרי", "לדינרין"]) ∧
    (pairValue false g s < pairValue true g s → s < g) := by
  refine ⟨by decide, ?_⟩
  simp [pairValue] <;> omega

end Talmud.TheTwoPluralsForDinars
