import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54b:11-12. Rav Pappa bar Shmuel proposes two swatches at birth in place of an earlier one-swatch explanation after shearing. Both proposals are challenged.
MODEL: Test whether one observation could satisfy both descriptions. Compare predictions rather than accepted practice.
-/
namespace Talmud.CompetingEweAccounts
open Catalog

def test (v : Person) (shorn birth : Prop) (count : Nat) (later : Prop) := v=«rav-pappa-b-shmuel» ∧ (later ∧ birth ∧ count=2 ∨ ¬later ∧ shorn ∧ count=1)

theorem criterion (s b : Prop) (n : Nat) :
    ¬(test «rav-pappa-b-shmuel» s b n False ∧ test «rav-pappa-b-shmuel» s b n True) := by
  simp [test] at * <;> grind

theorem boundary (s b : Prop) :
    (∃ n, test «rav-pappa-b-shmuel» s b n False ∧ test «rav-pappa-b-shmuel» s b (n+1) True) ↔ s ∧ b := by
  constructor
  · rintro ⟨n,h,k⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨1,by simp [test,h.1,h.2]⟩

end Talmud.CompetingEweAccounts
