import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 24a:1. Shmuel gives a sela-sized threshold and Rabbi Yose ben Avin specifies the area between the fins.
MODEL: Measure area in a positive number of smaller units per sela. Separate qualifying area from the rest and compare the plain wording with its qualification, without inferring a dispute.
-/
namespace Talmud.FishDryingRegion
open Catalog

def test (v : Person) (t i o : Nat) := 0<t ∧ (v=«shmuel-(amora)» ∧ t≤i+o ∨ v=«rebbi-yose-b-rebbu-abun» ∧ t≤i)

theorem criterion (t i o : Nat) :
    test «shmuel-(amora)» t i o ∧ ¬test «rebbi-yose-b-rebbu-abun» t i o ↔ i<t ∧ t-i≤o := by
  simp [test,«shmuel-(amora)»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (t i o k : Nat) (h : test «shmuel-(amora)» t i o) (q : k≤o) :
    test «rebbi-yose-b-rebbu-abun» t (i+k) (o-k) ↔ t-i≤k ∧ i+k+(o-k)=i+o := by
  simp [test,«shmuel-(amora)»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.FishDryingRegion
