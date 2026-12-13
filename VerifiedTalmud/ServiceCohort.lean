import VerifiedTalmud.Catalog
/-! 25b:5. INFERENCE Rabbi Hiyya’s teaching links twelve companions to a single lottery winner. Index the designated places consecutively starting at the winner. -/
namespace Talmud.ServiceCohort
open Catalog

def drawn (p : Person) (start rank : Nat) :=
  p = «rabbi-chiyya» ∧ start ≤ rank ∧ rank ≤ start + 12

theorem extent (s r : Nat) : drawn «rabbi-chiyya» s r ↔ ∃ i < 13, r = s + i := by
  simp [drawn]
  constructor
  · intro h; exact ⟨r-s,by omega,by omega⟩
  · rintro ⟨i,a,b⟩; omega

theorem disjoint (s t : Nat) (h : s ≤ t) :
    (¬∃ r, drawn «rabbi-chiyya» s r ∧ drawn «rabbi-chiyya» t r) ↔ s + 13 ≤ t := by
  unfold drawn
  constructor
  · intro h; apply Classical.byContradiction; intro k; exact h ⟨t,⟨rfl,by omega,by omega⟩,⟨rfl,by omega,by omega⟩⟩
  · rintro h ⟨r,⟨_,_,a⟩,⟨_,b,_⟩⟩; omega

end Talmud.ServiceCohort
