import VerifiedTalmud.Catalog
/-! 113a:18. Rav Ashi asks about Rabbi Elazar’s position. The first possibility, completed on 113b, rules out capacity at betrothal followed by its loss at divorce. The alternative on 113b allows capacity to vary. This is the dilemma in the text, without assuming either account as fact. -/
namespace Talmud.TwoKindsOfUncertaintyInYevamot
open Catalog

def words : List String := ["בעא", "רב", "אשי", "מ\"ט", "דר'", "אלעזר", "מיפשט", "פשיטא", "לי'", "דחרש", "דעתא", "קלישתא", "הוא", "ומיהו", "מספקא", "לי'", "אי", "דעתא", "צילותא"]

abbrev mismatch214 (atMarriage atDivorce : Bool) := atMarriage && !atDivorce

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 4).take 2 = ["דר'", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 4 = ["בעא", "רב", "אשי", "מ\"ט"]) ∧
    (mismatch214 c c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 13).take 6 = ["ומיהו", "מספקא", "לי'", "אי", "דעתא", "צילותא"]) ∧
    (mismatch214 m d = true ↔ m = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.TwoKindsOfUncertaintyInYevamot
