import VerifiedTalmud.Catalog
/-! 67a:4–5. Take the last three words of the question, including the two words asking why. Let additional denote membership in one of the three further classes, with other requirements met. -/
namespace Talmud.AbayeAndTheExtraCorpseQualifier
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "אביי", "לעולם", "מקרא", "קמא", "אם", "כן", "ניכתוב", "רחמנא", "איש", "איש", "כי", "יהיה", "טמא", "לנפש", "למה", "לי"]
def paragraph5 : List String := ["וכי", "תימא", "האי", "לנפש", "להכי", "הוא", "דאתא", "הטמא", "מת", "הוא", "דנדחה", "לפסח", "שני", "אבל", "שאר", "טמאין", "לא", "והתניא", "יכול", "לא", "יהו", "עושין", "פסח", "שני", "אלא", "טמאי", "מתים", "ושהיה", "בדרך", "רחוקה", "זבין", "ומצורעין", "ובועלי", "נדות", "מניין", "ת\"ל", "איש", "איש", "לנפש", "דכתב", "רחמנא", "למה", "לי"]

def words : List String := paragraph4 ++ paragraph5
abbrev eligible (corpse distant additional : Bool) := corpse || distant || additional

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "אביי", "לעולם", "מקרא", "קמא"] ∧
     (words.drop 10).take 8 = ["איש", "איש", "כי", "יהיה", "טמא", "לנפש", "למה", "לי"]) ∧
    (paragraph4.reverse.take 3 = ["לי","למה","לנפש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c d a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["אלא", "טמאי", "מתים", "ושהיה", "בדרך", "רחוקה"] ∧
     (words.drop 48).take 8 = ["זבין", "ומצורעין", "ובועלי", "נדות", "מניין", "ת\"ל", "איש", "איש"]) ∧
    (eligible c d a ≠ (c || d) ↔ c = false ∧ d = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> cases a <;> decide

end Talmud.AbayeAndTheExtraCorpseQualifier
