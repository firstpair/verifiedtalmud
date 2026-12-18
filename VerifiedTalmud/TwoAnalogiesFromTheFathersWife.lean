import VerifiedTalmud.Catalog
/-! 45b:4. The first view infers the child’s status from the failure of betrothal in this union. The alternative in 45b:5 also tests capacity elsewhere. The comparison is confined to the proposed analogies in 45b:4–5. Both include the precedent where betrothal fails here alone. -/
namespace Talmud.TwoAnalogiesFromTheFathersWife
open Catalog

def words : List String := ["ושניהם", "לא", "למדוה", "אלא", "מאשת", "אב", "מאן", "דפסיל", "סבר", "מה", "אשת", "אב", "דלא", "תפסי", "בה", "קדושין", "[הולד", "ממזר]", "אף", "כל", "דלא", "תפסי", "בה", "קדושין", "הולד", "ממזר"]

abbrev broad1754 (canBetroth : Bool) := !canBetroth
abbrev narrow1754 (here elsewhere : Bool) := !here && elsewhere

theorem textualCase (e : Bool) :
    ((words.drop 9).take 7 = ["מה", "אשת", "אב", "דלא", "תפסי", "בה", "קדושין"] ∧
     (words.drop 18).take 8 = ["אף", "כל", "דלא", "תפסי", "בה", "קדושין", "הולד", "ממזר"]) ∧
    (broad1754 false = true ∧ (narrow1754 false e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h e : Bool) :
    ((words.drop 0).take 6 = ["ושניהם", "לא", "למדוה", "אלא", "מאשת", "אב"] ∧
     (words.drop 6).take 3 = ["מאן", "דפסיל", "סבר"]) ∧
    (broad1754 h ≠ narrow1754 h e ↔ h = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.TwoAnalogiesFromTheFathersWife
