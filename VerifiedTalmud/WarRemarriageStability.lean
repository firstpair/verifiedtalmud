import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:1:4. Rabbi distinguishes those who already remarried from those who did not.
MODEL: Use retained marital outcomes under the reported ruling on this testimony. Keeping a marriage does not authorize a new one on the same evidence.
-/
namespace Talmud.WarRemarriageStability
open Catalog

def test (v : Person) (a b : Prop) := v=«rabi» ∧ (((a → b) ∧ (¬a → ¬b)))

theorem criterion (a b c : Prop) (h : test «rabi» a b) (q : test «rabi» b c) :
    test «rabi» a c ∧ (a ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (∃ c : Prop, test «rabi» a c ∧ test «rabi» b c) ↔ (a ↔ b) := by
  constructor
  · rintro ⟨c,h,q⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨a, by simp [test], by simp [test,h]⟩

end Talmud.WarRemarriageStability
