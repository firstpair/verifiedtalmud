import VerifiedTalmud.Catalog

namespace Talmud.ImpuritySources
open Catalog

/- SOURCE: Meilah 17b:10,12–13.
MODELING: Use increasing degree numbers along a chain. Reaching a common degree may take several links. Distinguish Rava’s reading of Simeon from Ashi’s convergence argument. No general rule for other foods. -/

def step (x y : Nat) := y = x+1
def reading (via speaker : Person) (x y : Nat) :=
  via = «rava» ∧ speaker = «shimon-bar-yochai» ∧ step x y
def common (authority : Person) (x y z : Nat) :=
  authority = «rav-ashi» ∧ ∃ a b, 0 < a ∧ 0 < b ∧ x+a = z ∧ y+b = z

theorem direction {x y} (h : reading «rava» «shimon-bar-yochai» x y) :
    ¬ step y x := by
  unfold reading step at h
  unfold step
  omega

theorem commonTarget {x y} (h : reading «rava» «shimon-bar-yochai» x y) (z : Nat) :
    common «rav-ashi» x y z ↔ y < z := by
  unfold reading step at h
  constructor
  · rintro ⟨_,a,b,t⟩
    omega
  · intro t
    exact ⟨rfl,z-x,z-y,by omega⟩

theorem third : common «rav-ashi» 1 2 3 ∧ ¬ step 1 3 ∧ step 2 3 := by
  exact ⟨⟨rfl,2,1,by omega⟩,by unfold step; omega,rfl⟩

theorem notConverse : common «rav-ashi» 2 1 3 ∧ ¬ reading «rava» «shimon-bar-yochai» 2 1 := by
  refine ⟨⟨rfl,1,2,by omega⟩,?_⟩
  unfold reading step
  omega

end Talmud.ImpuritySources
