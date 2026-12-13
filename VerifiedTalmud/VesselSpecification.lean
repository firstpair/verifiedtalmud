import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 3a:11-12. Rabbi Shimon makes the vessel designation nonbinding for both formulations.
MODEL: Consider otherwise correct meal offerings. Compare his fulfillment result with the stricter treatment of a specified portion brought in a different vessel.
-/
namespace Talmud.VesselSpecification
open Catalog

def test (v : Person) (otherDefect : Prop) (obligations valid : Nat) := v=«shimon-bar-yochai» ∧ ¬otherDefect ∧ valid=obligations

theorem criterion (d : Prop) (o m n : Nat) (h : test «shimon-bar-yochai» d o n) (k : m≤o) :
    n-(o-m)=m ∧ (o-m<n ↔ m>0) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (o n k : Nat) (h : test «shimon-bar-yochai» d o n) :
    test «shimon-bar-yochai» d (o+k) n ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.VesselSpecification
