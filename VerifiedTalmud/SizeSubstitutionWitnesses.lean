import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106b:9-12. Rav Ashi’s explanation depends on Rabbi refusing a larger substitute in both the meal and animal cases.
MODEL: Let m and a be acceptance of enlargement in each case. Retain Rabbi’s refusal wherever the respective teaching is available, indexed by x and y. No inference across categories is assumed.
-/
namespace Talmud.SizeSubstitutionWitnesses
open Catalog

def test (v w : Person) (x y m a : Prop) := v=«rav-ashi» ∧ w=«rabi» ∧ ((x → ¬m) ∧ (y → ¬a))

theorem criterion (x y : Prop) :
    test «rav-ashi» «rabi» x y True False ↔ ¬x := by
  simp [test,«rav-ashi»,«rabi»] at * <;> grind

theorem boundary (x y : Prop) :
    (¬test «rav-ashi» «rabi» x y True False ∧ ¬test «rav-ashi» «rabi» x y False True) ↔ x ∧ y := by
  simp [test,«rav-ashi»,«rabi»] at * <;> grind

end Talmud.SizeSubstitutionWitnesses
