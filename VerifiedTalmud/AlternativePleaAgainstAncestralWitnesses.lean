import VerifiedTalmud.Catalog
/-! 31a:2–3. The possessor could have pleaded purchase backed by years of possession. The other party has witnesses to ancestral ownership. Compare only the credibility inference. Vary availability of the stronger alternative plea and the opposing testimony independently. -/
namespace Talmud.AlternativePleaAgainstAncestralWitnesses
open Catalog

def paragraph2 : List String := ["זה", "אומר", "של", "אבותי", "וזה", "אומר", "של", "אבותי", "האי", "אייתי", "סהדי", "דאבהתיה", "היא", "והאי", "אייתי", "סהדי", "דאכלה", "שני", "חזקה"]
def paragraph3 : List String := ["אמר", "רבה", "מה", "לו", "לשקר", "אי", "בעי", "א\"ל", "מינך", "זבנתה", "ואכלתיה", "שני", "חזקה", "א\"ל", "אביי", "מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]

def words : List String := paragraph2 ++ paragraph3
abbrev credit (abaye betterPlea adverseWitnesses : Bool) := betterPlea && !(abaye && adverseWitnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 11 = ["האי", "אייתי", "סהדי", "דאבהתיה", "היא", "והאי", "אייתי", "סהדי", "דאכלה", "שני", "חזקה"] ∧
     (words.drop 19).take 5 = ["אמר", "רבה", "מה", "לו", "לשקר"] ∧
     (words.drop 32).take 9 = ["א\"ל", "אביי", "מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]) ∧
    (credit false true true = true ∧ credit true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["מינך", "זבנתה", "ואכלתיה", "שני", "חזקה"] ∧
     (words.drop 34).take 7 = ["מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]) ∧
    (credit false p w ≠ credit true p w ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.AlternativePleaAgainstAncestralWitnesses
