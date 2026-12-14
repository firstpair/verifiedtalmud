import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 67a:4. Rabbah bar bar Hana reports Rabbi Yohanan’s distinction between initial detriment and improvement followed by detriment.
MODEL: Represent arrival of vinegar, heating and final assessment in a dish hot at assessment. Exclude simultaneous initial events. The flag records permission from the immediate detriment rationale.
-/
namespace Talmud.VinegarHistory
open Catalog

def test (v w : Person) (p : Prop) (a h t : Nat) := v=«rabbah-bar-bar-chanah» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a<t ∧ h<t ∧ (p ∧ h<a ∨ ¬p ∧ a<h))

theorem criterion (a h t : Nat) :
    test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» True a h t ∨ test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» False a h t ↔ max a h<t ∧ a≠h := by
  simp [test,«rabbah-bar-bar-chanah»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a h t k : Nat) (q : test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» False a h t) :
    test «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» True (a+k) h t ↔ h-a<k ∧ k<t-a := by
  simp [test,«rabbah-bar-bar-chanah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.VinegarHistory
