import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 53b:11-12. Rabbi Yehuda describes a single pedestal and removal of the first bowl before placing the second.
MODEL: Use consecutive event indices for removing at r and placing at p. On two pedestals either order is feasible. Exclude simultaneous actions. Compare capacity only.
-/
namespace Talmud.OneStandExchangeOrder
open Catalog

def test (v : Person) (u : Prop) (r p : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (r≠p ∧ (u → r<p))

theorem criterion (r p : Nat) :
    test «rabbi-yehudah-b-ilai» False r p ∧ ¬test «rabbi-yehudah-b-ilai» True r p ↔ p<r := by
  simp [test] at * <;> grind

theorem boundary (r p : Nat) (h : test «rabbi-yehudah-b-ilai» True r p) :
    (p-r=1 ↔ ¬∃ k : Nat, r<k ∧ k<p) := by
  simp [test] at h
  constructor
  · intro he hx
    obtain ⟨k,h1,h2⟩ := hx
    omega
  · intro he
    apply Classical.byContradiction
    intro hx
    exact he ⟨r+1,by omega,by omega⟩

end Talmud.OneStandExchangeOrder
