import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 96a:3-4. Rabba bar Avuha reports a metal Temple oven. The answer distinguishes cleansing from fitness as a service vessel.
MODEL: Compare metal with earthenware only. Assume internal firing addresses absorption, keeping the service-vessel constraint independent.
-/
namespace Talmud.OvenClassification
open Catalog

def test (v : Person) (metal clean service : Prop) := v=«rabbah-b-avuha» ∧ clean ∧ (service → metal)

theorem gap (c s : Prop) :
    (test «rabbah-b-avuha» True c s ∧ ¬test «rabbah-b-avuha» False c s) ↔ c ∧ s := by
  simp [test] at * <;> grind

theorem barrier (m : Prop) :
    (¬test «rabbah-b-avuha» m True True ∧ test «rabbah-b-avuha» m True False) ↔ ¬m := by
  simp [test] at * <;> grind

end Talmud.OvenClassification
