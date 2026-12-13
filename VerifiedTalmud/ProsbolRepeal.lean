import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 36b:6. If Hillel’s enactment is permanent, repeal requires superiority in wisdom and number. Samuel’s conditional statement does not resolve its scope.
MODEL: Compare this barrier to repeal only on two ordered scales.
-/
namespace Talmud.ProsbolRepeal
open Catalog

def clears (origin : Person) (permanent : Bool) (w n x y : Nat) :=
  origin=«hillel» ∧ (permanent=false ∨ (w<x ∧ n<y))

theorem ambiguity (w n x y : Nat) :
    (clears «hillel» true w n x y ↔ clears «hillel» false w n x y) ↔ w<x ∧ n<y := by
  simp [clears]

theorem commonStep (w n x y k : Nat) :
    clears «hillel» true w n (x+k) (y+k) ↔ max (w+1-x) (n+1-y)≤k := by
  simp [clears]; omega

theorem future (w n x y : Nat) :
    ∃ k, ∀ p, clears «hillel» p w n (x+k) (y+k) := by
  exact ⟨w+n+1, fun p => ⟨rfl,Or.inr ⟨by omega,by omega⟩⟩⟩

end Talmud.ProsbolRepeal
