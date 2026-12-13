import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:5:5. Simon partitions the actors of the cow, festival and atonement episodes.
MODEL: Anonymous actor identifiers. Each proposed pair is distinct from the remaining actor.
-/
namespace Talmud.ThreeAccounts
open Catalog

def partition (v : Person) (cow feast fast : Nat) :=
  v=«rabbi-simon» ∧ ((cow=feast ∧ cow≠fast) ∨ (cow=fast ∧ cow≠feast))

theorem invariant (c f a : Nat) :
    partition «rabbi-simon» c f a ↔ f≠a ∧ (c=f ∨ c=a) := by
  simp [partition]; grind

theorem uncertain (f a : Nat) (h : f≠a) :
    ∃ c d, c≠d ∧ partition «rabbi-simon» c f a ∧ partition «rabbi-simon» d f a := by
  exact ⟨f,a,h,by simp [partition,h],by simp [partition,Ne.symm h]⟩

end Talmud.ThreeAccounts
