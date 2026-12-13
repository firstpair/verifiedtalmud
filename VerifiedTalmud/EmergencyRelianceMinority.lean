import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 46a:12-14. The Gemara distinguishes what Rabbi Yehuda HaNasi recalled about Elazar’s minority from a binding adverse ruling.
MODEL: Test the two candidate recollections. Model emergency reliance in the unresolved minority case and assume a binding adverse decision bars it.
-/
namespace Talmud.EmergencyRelianceMinority
open Catalog

def test (v : Person) (settled many emergency : Prop) := v=«rabi» ∧ ¬settled ∧ (¬many ∨ emergency)

theorem criterion (s m e : Prop) :
    test «rabi» s m e ∧ ¬test «rabi» s m False ↔ ¬s ∧ m ∧ e := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) :
    (∃ m : Prop, test «rabi» s m True ∧ ¬test «rabi» s m False) ↔ ¬s := by
  constructor
  · rintro ⟨m,h,_⟩
    exact h.2.1
  · intro h
    exact ⟨True,by simp [test,h],by simp [test]⟩

end Talmud.EmergencyRelianceMinority
