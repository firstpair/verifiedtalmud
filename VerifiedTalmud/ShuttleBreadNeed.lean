import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 49b:3-5. The dispute over removing benefit must be taught for both bread and a woven garment.
MODEL: Compare the two possible concessions to Rabbi Eliezer or to the Rabbis based on whether the original forbidden material remains. Flags encode permission by the proposed remedy in each case.
-/
namespace Talmud.ShuttleBreadNeed
open Catalog

def test (v : Person) (e b r g : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((e ∧ ¬b) ∧ (r ∧ ¬g))

theorem criterion (e b r g : Prop) (q : test «rabbi-eliezer-b-hyrcanus» e b r g) :
    (e ↔ r) ∧ (b ↔ g) ∧ ¬(e ↔ g) := by
  simp [test] at * <;> grind

theorem boundary (e b r g : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» e b r g ∧ test «rabbi-eliezer-b-hyrcanus» e b True False ↔ e ∧ ¬b ∧ (¬r ∨ g) := by
  simp [test] at * <;> grind

end Talmud.ShuttleBreadNeed
