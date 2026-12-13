import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 21a:2-3. The response invokes repeated delay for Rabbi Yishmael and distinguishes an allusion from a proof when the example may concern a different group.
MODEL: Separate existence of an example from a transfer premise. Test a proposed conclusion about the target class.
-/
namespace Talmud.RepeatedDelayAllusion
open Catalog

def test (v : Person) (precedent same target : Prop) := v=«rabbi-yishmael-b-elisha» ∧ precedent ∧ (same → precedent → target)

theorem criterion (e s t : Prop) :
    test «rabbi-yishmael-b-elisha» e s t ∧ ¬t ↔ e ∧ ¬s ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    test «rabbi-yishmael-b-elisha» e s False ∧ test «rabbi-yishmael-b-elisha» e s True ↔ e ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.RepeatedDelayAllusion
