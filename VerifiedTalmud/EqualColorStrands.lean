import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 71b:14. Rav Ashi requires equal strand counts in three colors and rejects twenty-eight.
MODEL: Whole strands, three equal bundles. The neighboring totals below are arithmetic possibilities only.
-/
namespace Talmud.EqualColorStrands
open Catalog

def equalColors (v : Person) (total : Nat) :=
  v=«rav-ashi» ∧ ∃ n : Nat, n+n+n=total

theorem criterion (t : Nat) :
    equalColors «rav-ashi» t ↔ t%3=0 := by
  constructor
  · rintro ⟨_,n,k⟩; omega
  · intro h; exact ⟨rfl,t/3,by omega⟩

theorem neighbors (t : Nat) (p : 26≤t) (q : t≤31) :
    equalColors «rav-ashi» t ↔ t=27 ∨ t=30 := by
  rw [criterion]; omega

end Talmud.EqualColorStrands
