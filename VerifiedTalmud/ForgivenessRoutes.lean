import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 87a:9-10. Rabbi Abbahu’s reply distinguishes forgiveness after a personal wrong from repentance and good deeds.
MODEL: Track only the stated responses for the two classes. Do not assume they exhaust conditions of atonement.
-/
namespace Talmud.ForgivenessRoutes
open Catalog

def test (v : Person) (h f r g : Prop) := v=«rabbi-abahu» ∧ ((h ∧ f ∨ ¬h ∧ r ∧ g))

theorem criterion (f r g : Prop) :
    test «rabbi-abahu» True f r g ∧ test «rabbi-abahu» False f r g ↔ f ∧ r ∧ g := by
  simp [test] at * <;> grind

theorem boundary (h r g : Prop) :
    test «rabbi-abahu» h False r g ∧ test «rabbi-abahu» h True r g ↔ ¬h ∧ r ∧ g := by
  simp [test] at * <;> grind

end Talmud.ForgivenessRoutes
