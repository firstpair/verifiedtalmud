import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87a:13-14. Rabbi Yohanan’s contrast explains use of a reed for wine.
MODEL: Given a need to signal and only two available channels, disallow a harmful channel. Model the reported contrast as speech harmful only for wine and take a reed to be harmless.
-/
namespace Talmud.WineSignalChoice
open Catalog

def test (v : Person) (r s l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((s ∨ r) ∧ (s → ¬l))

theorem criterion (r s : Prop) (h : test «rabbi-yochanan-b-napacha» r s True) :
    r ∧ ¬s ∧ test «rabbi-yochanan-b-napacha» r s False := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    test «rabbi-yochanan-b-napacha» r s False ∧ ¬test «rabbi-yochanan-b-napacha» r s True ↔ s := by
  simp [test] at * <;> grind

end Talmud.WineSignalChoice
