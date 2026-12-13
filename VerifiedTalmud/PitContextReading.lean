import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 66a:1-3. Rav Aḥa son of Rava tests a proposed reading by comparison with the pit. The payment clause supplies an independent duty.
MODEL: Encode the challenge as incompatibility between optionality and liability for omission. The separate bird context is left open.
-/
namespace Talmud.PitContextReading
open Catalog

def test (v : Person) (optionalDuty pays duty : Prop) := v=«rav-aha-b-rava» ∧ (pays → duty) ∧ (optionalDuty → ¬duty)

theorem criterion (o p d : Prop) (h : test «rav-aha-b-rava» o p d) :
    (p → ¬o) ∧ (o → ¬p) := by
  simp [test] at * <;> grind

theorem boundary (o p : Prop) :
    (∃ d : Prop, test «rav-aha-b-rava» o p d) ↔ ¬(o ∧ p) := by
  constructor
  · rintro ⟨d,h⟩ k
    exact (criterion o p d h).1 k.2 k.1
  · intro h
    exact ⟨p,rfl,id,by grind⟩

end Talmud.PitContextReading
