import VerifiedTalmud.Catalog
/-! 53b:11. The proposed exception would distinguish worship after the calf episode from worship during it. Assume the available observations coincide. No deterministic classification on those observations can reproduce two different verdicts. -/
namespace Talmud.AsheraDateIndistinguishable
open Catalog

def words : List String := ["אימא", "כל", "דבהדי", "עגל", "ניתסרו", "מכאן", "ואילך", "נישתרי", "מאן", "מוכח:"]

def proposedPermission (later : Bool) := later
def observable (_later : Bool) : Unit := ()

theorem textualCase  :
    ((words.drop 1).take 7 = ["כל", "דבהדי", "עגל", "ניתסרו", "מכאן", "ואילך", "נישתרי"]) ∧
    (proposedPermission true ≠ proposedPermission false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (decideFromObservation : Unit → Bool) :
    ((words.drop 8).take 2 = ["מאן", "מוכח:"]) ∧
    (¬ ∀ b, decideFromObservation (observable b) = proposedPermission b) := by
  refine ⟨by decide, ?_⟩
  intro h
  have p := h true
  have q := h false
  simp [observable, proposedPermission] at p q
  simp [p] at q

end Talmud.AsheraDateIndistinguishable
