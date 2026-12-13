import VerifiedTalmud.Catalog
/-! 25b:13. Rava’s lower bound is modeled in days, independently of other requirements for purification. -/
namespace Talmud.CorpseImpurityFloor
open Catalog

def longEnough (p : Person) (days : Nat) := p = «rava» ∧ 7 ≤ days


theorem deficit (days more : Nat) :
    longEnough «rava» (days + more) ↔ 7 - days ≤ more := by simp [longEnough]; omega

theorem least (d : Nat) :
    longEnough «rava» d ∧ ¬longEnough «rava» (d - 1) ↔ d = 7 := by simp [longEnough]; omega

end Talmud.CorpseImpurityFloor
