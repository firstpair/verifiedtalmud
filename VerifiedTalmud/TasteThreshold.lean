import VerifiedTalmud.Catalog
/-! Shabbat 152a:9–10. Rav’s reply contrasts Barzillai at eighty
with the maidservant at ninety-two. Test a uniform threshold explanation
of these two reports, without endorsing a general claim about aging. -/
namespace Talmud.TasteThreshold
open Catalog

def fits (p : Person) (cutoff : Nat) := p = «barzilai-the-giladi» ∧ cutoff ≤ 80
def tastes (n cutoff : Nat) := n < cutoff
theorem counterexample (k : Nat) (h : fits «barzilai-the-giladi» k) : ¬tastes 92 k := by
  unfold fits at h
  unfold tastes
  omega
theorem inconsistent : ¬∃ k, fits «barzilai-the-giladi» k ∧ tastes 92 k := by
  rintro ⟨k,h,g⟩
  exact counterexample k h g
theorem individual (n : Nat) :
    (∃ k, fits «barzilai-the-giladi» k ∧ tastes 92 (k+n)) ↔ 13 ≤ n := by
  simp only [fits,tastes]
  constructor
  · rintro ⟨k,h,g⟩
    omega
  · intro h
    exact ⟨80,⟨trivial,Nat.le_refl _⟩,by omega⟩

end Talmud.TasteThreshold
