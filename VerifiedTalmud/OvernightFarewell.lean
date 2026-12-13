import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 9a:20-21. Yehuda son of converts and his companion invoke Rabbi Shimon’s lesson after staying in town overnight.
MODEL: Test the initial second farewell only. Count evenings by the following morning boundary and require continued presence in town.
-/
namespace Talmud.OvernightFarewell
open Catalog

def test (v : Person) (evening departure : Nat) (sameCity : Prop) := (v=«judah-the-son-of-converts» ∨ v=«shimon-bar-yochai») ∧ sameCity ∧ evening<departure

theorem criterion (e d k : Nat) (c : Prop) (h : test «judah-the-son-of-converts» e d c) :
    test «shimon-bar-yochai» (e+k) d c ↔ k<d-e := by
  simp [test,«judah-the-son-of-converts»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (e d k : Nat) (c : Prop) :
    ¬test «judah-the-son-of-converts» e d c ∧ test «shimon-bar-yochai» e (d+k) c ↔ c ∧ d≤e ∧ e<d+k := by
  simp [test,«judah-the-son-of-converts»,«shimon-bar-yochai»] at * <;> grind

end Talmud.OvernightFarewell
