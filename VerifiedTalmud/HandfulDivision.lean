import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 58b:2. Rava gives a two-olive minimum for a handful and one olive for a significant burning.
MODEL: Use tenths of an olive and test hypothetical partitions by quantity alone. No claim of permission or sufficiency under other rules.
-/
namespace Talmud.HandfulDivision
open Catalog

def enough (v : Person) (total part : Nat) :=
  v=«rava» ∧ 20≤total ∧ part≤total ∧ 10≤part

theorem partition (t p : Nat) :
    (enough «rava» t p ∧ enough «rava» t (t-p)) ↔ 10≤p ∧ p+10≤t := by
  simp [enough]; omega

theorem uniqueMinimum (t : Nat) (h : 20≤t) :
    (∀ p, enough «rava» t p → enough «rava» t (t-p) → p=t-p) ↔ t=20 := by
  constructor
  · intro e; have k := e 10 (by simp [enough]; omega) (by simp [enough]; omega); omega
  · intro e p a b; unfold enough at *; omega

end Talmud.HandfulDivision
