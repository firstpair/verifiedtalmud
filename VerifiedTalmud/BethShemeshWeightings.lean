import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 35b:2. Rabbi Abbahu and Rabbi Elazar give reciprocal readings of seventy and fifty thousand without individual attribution.
MODEL: Compare numerical products only. The second interpretation speaks in Sanhedrin units, so numerical agreement does not identify their referents.
-/
namespace Talmud.BethShemeshWeightings
open Catalog

def test (v w : Person) (n k : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-elazar-b-pedat» ∧ (n=70 ∧ k=50000 ∨ n=50000 ∧ k=70)

theorem criterion (n k : Nat) (h : test «rabbi-abahu» «rabbi-elazar-b-pedat» n k) :
    n+k=50070 ∧ n≠k ∧ test «rabbi-abahu» «rabbi-elazar-b-pedat» k n := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbi-abahu» «rabbi-elazar-b-pedat» n k) :
    n*k=3500000 := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at h
  cases h <;> rename_i q <;> rcases q with ⟨rfl,rfl⟩ <;> decide

end Talmud.BethShemeshWeightings
