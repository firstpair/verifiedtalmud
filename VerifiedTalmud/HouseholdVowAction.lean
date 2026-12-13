import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 81b:2-5. Rabban Gamliel calls for nullification even for the service vows which the previous view calls unnecessary.
MODEL: Compare intervention counts in the listed relationship cases and service cases only, with each vow separate.
-/
namespace Talmud.HouseholdVowAction
open Catalog

def test (v : Person) (relationship service intervened : Nat) := v=«rabban-gamliel» ∧ intervened=relationship+service

theorem criterion (r s n : Nat) (h : test «rabban-gamliel» r s n) :
    n-r=s ∧ (n>r ↔ s>0) := by
  simp [test] at * <;> grind

theorem boundary (r s n k : Nat) (h : test «rabban-gamliel» r s n) :
    test «rabban-gamliel» (r+k) (s-k) n ↔ k≤s := by
  simp [test] at * <;> grind

end Talmud.HouseholdVowAction
