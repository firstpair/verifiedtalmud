import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 9b:1-2. Rav Pappa identifies the accompaniment and rejects equating it with the offering itself.
MODEL: Compare eligibility from actual remnants with the proposed inclusion of an accompanying meal offering. Ignore other potential impediments.
-/
namespace Talmud.AccompanyingOfferingRemnant
open Catalog

def test (v : Person) (i a m : Prop) := v=«rav-pappa» ∧ (a ∨ i ∧ m)

theorem criterion (a m : Prop) :
    test «rav-pappa» True a m ∧ ¬test «rav-pappa» False a m ↔ m ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (i a : Prop) :
    (test «rav-pappa» i a True ↔ test «rav-pappa» i a False) ↔ a ∨ ¬i := by
  simp [test] at * <;> grind

end Talmud.AccompanyingOfferingRemnant
