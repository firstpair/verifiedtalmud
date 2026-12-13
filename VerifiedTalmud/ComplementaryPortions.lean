import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 105b:6-8. Abaye cites Rabbi Shimon’s acceptance of one measure drawn from two. The discussion assigns portions conditionally.
MODEL: Model two equal stocks of loaves and wafers and a first offering of that same size. This verifies quantities only.
-/
namespace Talmud.ComplementaryPortions
open Catalog

def test (v : Person) (size loaves wafers : Nat) := v=«shimon-bar-yochai» ∧ loaves+wafers=size

theorem complement (n l w : Nat) (h : test «shimon-bar-yochai» n l w) :
    test «shimon-bar-yochai» n (n-l) (n-w) ∧ n-l=w ∧ n-w=l := by
  simp [test] at * <;> omega

theorem identical (n l w : Nat) (h : test «shimon-bar-yochai» n l w) :
    (n-l=l ∧ n-w=w) ↔ l=w := by
  simp [test] at * <;> omega

theorem possible (n : Nat) :
    (∃ k, test «shimon-bar-yochai» n k k) ↔ n%2=0 := by
  constructor
  · rintro ⟨k,h⟩; unfold test at h; omega
  · intro p; exact ⟨n/2,by simp [test]; omega⟩

end Talmud.ComplementaryPortions
