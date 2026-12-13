import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 105a:18-20. Rabbi Yirmeya tests the five offerings against Rabbi Shimon’s permission to mix. The English explains the count of fourteen.
MODEL: Index the three nonbaked choices first. Index baked compositions by loaf count starting at index three, including both pure endpoints.
-/
namespace Talmud.BakedPossibilities
open Catalog

def test (v : Person) (n index loaves wafers : Nat) := v=«rabbi-yirmeyah» ∧ loaves+wafers=n ∧ index=3+loaves

theorem range (n i : Nat) :
    (∃ l w, test «rabbi-yirmeyah» n i l w) ↔ 3≤i ∧ i<n+4 := by
  constructor
  · rintro ⟨l,w,h⟩; unfold test at h; omega
  · intro h; exact ⟨i-3,n-(i-3),by simp [test]; omega⟩

theorem injective (n i a b c d : Nat) (h : test «rabbi-yirmeyah» n i a b) (k : test «rabbi-yirmeyah» n i c d) :
    a=c ∧ b=d := by
  simp [test] at * <;> omega

theorem extra (n i l w : Nat) (h : test «rabbi-yirmeyah» n i l w) :
    (0<l ∧ 0<w) ↔ 3<i ∧ i<n+3 := by
  simp [test] at * <;> omega

end Talmud.BakedPossibilities
