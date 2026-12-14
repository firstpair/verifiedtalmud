import VerifiedTalmud.Catalog
/-! 46a:3–5. The flags mark a man, a stubborn and rebellious son, and the Rabbis’ view. “Him” excludes her for the Rabbis; Rabbi Eliezer hangs a woman too. The word excludes the stubborn and rebellious son from hanging on Rabbi Eliezer’s view; the Gemara then cites a baraita against this. -/
namespace Talmud.HangingTheExecutedMan
open Catalog

def paragraph3 : List String := ["האיש", "תולין", "וכו':", "מ\"ט", "דרבנן", "אמר", "קרא", "(דברים", "כא,", "כב)", "ותלית", "אותו", "אותו", "ולא", "אותה", "ור'", "אליעזר", "אותו", "בלא", "כסותו"]
def paragraph4 : List String := ["ורבנן", "אין", "הכי", "נמי", "אלא", "אמר", "קרא", "(דברים", "כא,", "כב)", "וכי", "יהיה", "באיש", "חטא", "איש", "ולא", "אשה"]
def paragraph5 : List String := ["ור'", "אליעזר", "האי", "וכי", "יהיה", "באיש", "מאי", "דריש", "ביה", "אמר", "ריש", "לקיש", "ההוא", "למעוטי", "בן", "סורר", "ומורה", "והתניא", "בן", "סורר", "ומורה", "נסקל", "ונתלה", "דברי", "ר'", "אליעזר", "אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "לרבות", "בן", "סורר", "ומורה", "מאי", "טעמא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev hanged (man rebelliousSon rabbisView : Bool) : Bool := if rabbisView then man else !rebelliousSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["ור'", "אליעזר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 3 = ["אותו", "ולא", "אותה"]) ∧
    (hanged false false true = false ∧ hanged false false false = true ∧ hanged true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 49).take 5 = ["ההוא", "למעוטי", "בן", "סורר", "ומורה"]) ∧
    (hanged true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HangingTheExecutedMan
