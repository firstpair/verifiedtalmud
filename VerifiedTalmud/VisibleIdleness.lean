import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:1:14. Yoḥanan distinguishes conspicuous idleness among local workers because ordinary inactivity is common.
MODEL: Compare possible choices for a traveler bound to refrain by local custom at home. Test whether work or abstention can meet that constraint without drawing notice from idleness. No ruling on which constraint should yield.
-/
namespace Talmud.VisibleIdleness
open Catalog

def test (v : Person) (homeRestricts surprising works : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (homeRestricts → ¬works) ∧ (¬works → ¬surprising)

theorem criterion (h s : Prop) :
    (∃ w, test «rabbi-yochanan-b-napacha» h s w) ↔ ¬(h ∧ s) := by
  constructor
  · rintro ⟨w,q⟩
    simp [test] at * <;> grind
  · intro q
    exact ⟨s,by simp [test] at * <;> grind⟩

theorem boundary (h s : Prop) :
    test «rabbi-yochanan-b-napacha» h s False ∧ ¬test «rabbi-yochanan-b-napacha» h s True ↔ h ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.VisibleIdleness
