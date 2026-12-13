import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 12b:9. Rava locates the dispute in the precise formulation, after the agreed cases in :8.
MODEL: Count half-cost units. Track independent counts of explicit half offerings, explicit whole offerings for half a nazirite, and disputed vows.
-/
namespace Talmud.SponsorWording
open Catalog

def cost (v : Option Person) (half whole mixed : Nat) :=
  half+2*whole+(if v=some «rabbi-meir» then 2*mixed else mixed)

theorem recover (h w m : Nat) :
    cost (some «rabbi-meir») h w m - cost none h w m=m := by
  simp [cost]; omega

theorem rephrase (h w m k : Nat) (p : k≤m) :
    cost (some «rabbi-meir») h (w+k) (m-k)=cost (some «rabbi-meir») h w m ∧ cost none h (w+k) (m-k)=cost none h w m+k := by
  simp [cost]; omega

theorem pair (n : Nat) :
    cost (some «rabbi-meir») 0 0 (2*n)=2*cost none 0 0 (2*n) ∧ cost none 0 0 (2*n)=2*n := by
  simp [cost]

end Talmud.SponsorWording
