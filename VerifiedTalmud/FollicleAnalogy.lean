import VerifiedTalmud.Catalog

namespace Talmud.FollicleAnalogy
open Catalog
set_option autoImplicit false

def separate (p : Person) (f : Nat → Nat) := p=«rabbah-b-nachmani» ∧ (∀ i j, f i=f j → i=j)

theorem collision (f : Nat → Nat) (x : separate «rabbah-b-nachmani» f) (i j : Nat) (a : i≠j) : f i≠f j ∧ f (i+1)≠f (j+1) := by
  exact ⟨fun h => a (x.2 _ _ h),fun h => a (Nat.succ.inj (x.2 _ _ h))⟩

theorem recover (f : Nat → Nat) (x : separate «rabbah-b-nachmani» f) (g : Nat → Nat) (h : ∀ i, f (g i)=f i) : ∀ i, g i=i := by
  exact fun i => x.2 _ _ (h i)

end Talmud.FollicleAnalogy
