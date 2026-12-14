import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 74b:8. Rava applies the long-term storage decree even to brief use.
MODEL: Compare intended storage function against a hypothetical duration-only trigger using a positive threshold. Model this decree alone.
-/
namespace Talmud.StorageVesselShortUse
open Catalog

def test (v : Person) (f : Prop) (d t : Nat) := v=«rava» ∧ (f ∧ 0<d ∧ 0<t)

theorem criterion (f : Prop) (d t : Nat) (q : 0<t) :
    test «rava» f d t ∧ ¬(t≤d) ↔ f ∧ 0<d ∧ d<t := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (d t x : Nat) (q : test «rava» f d t) :
    test «rava» f (d-x) t ↔ x<d := by
  simp [test] at * <;> grind

end Talmud.StorageVesselShortUse
