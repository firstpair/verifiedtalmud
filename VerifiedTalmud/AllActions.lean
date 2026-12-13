import VerifiedTalmud.Catalog

namespace Talmud.AllActions
open Catalog

/- SOURCE: Zevachim 8a:13–15.
MODELING: Rava’s derivation distinguishes identity of the offering throughout the acts from identification of its owner. Test the two requirements together, without assuming transfer to other cases. -/

def allActions (p : Person) (acts : Nat) (correct : Nat) (owner : Prop) := p=rava ∧ (correct=acts ∧ owner)

theorem criterion (acts : Nat) (correct : Nat) : allActions rava acts correct True ∧ ¬allActions rava acts correct False ↔ correct=acts := by
  unfold allActions at *
  grind

theorem consequence (acts : Nat) (correct : Nat) (owner : Prop) (h : allActions rava acts correct owner) : ¬allActions rava (acts+1) correct owner := by
  unfold allActions at *
  grind

end Talmud.AllActions
