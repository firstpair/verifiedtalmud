import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 26b:9-10. Rabbah distinguishes a vessel counted as already broken from one initially protected by cushions.
MODEL: At release distinguish inevitable loss from protected descent. In the two examples assume eventual damage. Model an intervening break or removal only as a change in the assessment, without assigning further liability.
-/
namespace Talmud.VesselDamageTiming
open Catalog

def test (v : Person) (p i b : Prop) := v=«rabbah-b-nachmani» ∧ ((p → ¬i) ∧ (¬p → i) ∧ (b → ¬i))

theorem criterion (p i : Prop) :
    test «rabbah-b-nachmani» p i True ↔ p ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (p i : Prop) (h : test «rabbah-b-nachmani» p i False) :
    (test «rabbah-b-nachmani» p i True ↔ p) ∧ ¬test «rabbah-b-nachmani» (¬p) i False := by
  simp [test] at * <;> grind

end Talmud.VesselDamageTiming
