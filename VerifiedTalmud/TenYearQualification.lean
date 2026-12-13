import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 34b:7. Ravin reports Johanan's statement. Nahman qualifies it by intention. The next narrative disputes whether elapsed time is enough to establish the premise.
MODEL: analyze the logic of a reported ancient prediction only. No physiological inference or medical advice.
-/
namespace Talmud.TenYearQualification
open Catalog

def applies (v : Person) (years : Nat) (unbroken intent : Prop) :=
  10 ≤ years ∧ unbroken ∧
  (v = «rabbi-yochanan-b-napacha» ∨ (v = «rav-nachman-b-yaakov» ∧ ¬intent))

theorem difference (n : Nat) (u i : Prop) :
    (applies «rabbi-yochanan-b-napacha» n u i ∧
      ¬applies «rav-nachman-b-yaakov» n u i) ↔ 10≤n ∧ u ∧ i := by
  simp [applies,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»]
  grind

theorem yearsAlone (n : Nat) :
    (∃ f : Prop, ∀ u i, applies «rav-nachman-b-yaakov» n u i ↔ f) ↔ n<10 := by
  constructor
  · rintro ⟨f,h⟩
    have a := h True False
    have b := h True True
    simp [applies,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»] at a b
    grind
  · intro h
    exact ⟨False,fun _ _ => by simp [applies,Nat.not_le.mpr h]⟩

end Talmud.TenYearQualification
