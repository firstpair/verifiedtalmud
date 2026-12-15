import VerifiedTalmud.Catalog
/-! 9a:21. Avin asks under the view forbidding repetition. Track one unchanged offering only. Count the first substitution and any further attempts. The continuation of the dilemma is outside this paragraph. -/
namespace Talmud.AvinsOpeningPremiseOnRepeatedSubstitution
open Catalog

def words : List String := ["בעי", "רבי", "אבין", "לדברי", "האומר", "אין", "ממירין", "וחוזרין", "וממירין", "הפריש", "אשם", "להתכפר", "בו", "והמיר", "בו"]

abbrev questioner := «rabbi-avin-(ravin)»
abbrev available (already : Nat) := already < 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 9 = ["בעי", "רבי", "אבין", "לדברי", "האומר", "אין", "ממירין", "וחוזרין", "וממירין"]) ∧
    (questioner = «rabbi-avin-(ravin)» ∧ available 0 ∧ ¬ available 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 9).take 6 = ["הפריש", "אשם", "להתכפר", "בו", "והמיר", "בו"]) ∧
    (¬ available (1 + n)) := by
  refine ⟨by decide, ?_⟩
  unfold available
  omega

end Talmud.AvinsOpeningPremiseOnRepeatedSubstitution
