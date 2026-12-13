import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:5:7. Rabbi Abbahu reports Rabbi Yohanan’s necessary condition of tasting forbidden substance itself.
MODEL: Treat the meat and milk objection as testing inclusion in the general class. Hearing the objection is not treated as an explicit retraction.
-/
namespace Talmud.MixtureTasteChallenge
open Catalog

def test (v w : Person) (s l t : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (s → l → t)

theorem criterion (s l : Prop) :
    (test «rabbi-abahu» «rabbi-yochanan-b-napacha» s l False ∧ l) ↔ ¬s ∧ l := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s l t : Prop) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» s l t) (q : s) :
    (¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» s l False ↔ l) ∧ (¬t → ¬l) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MixtureTasteChallenge
