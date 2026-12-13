import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 49a:9-12. Rava explains Rabban Shimon ben Gamliel’s division of the increase distinct from the offspring valuation.
MODEL: Restrict to the increasing-value case of the second baraita. Divide equally in half units and exclude damage and pain.
-/
namespace Talmud.IncrementDivision
open Catalog

def test (v : Person) (value gain husband wife : Nat) := v=«rava» ∧ husband=2*value+gain ∧ wife=gain

theorem ledger (v g h w : Nat) (p : test «rava» v g h w) :
    h+w=2*(v+g) ∧ h-w=2*v := by
  simp [test] at * <;> omega

theorem inverse (h w : Nat) :
    (∃ v g, test «rava» v g h w) ↔ w≤h ∧ (h-w)%2=0 := by
  constructor
  · rintro ⟨v,g,p⟩; unfold test at p; omega
  · intro k; exact ⟨(h-w)/2,w,by simp [test]; omega⟩

end Talmud.IncrementDivision
