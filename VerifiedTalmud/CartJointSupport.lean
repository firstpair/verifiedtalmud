import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:3:2. Rabbi Yohanan and Rav explain shared cart work by mutual assistance and carrying the connecting rope.
MODEL: Treat the explanations as distinct proposed sufficient grounds, not exhaustive rules of liability. Let a and b indicate each direction of assistance and r shared rope carrying.
-/
namespace Talmud.CartJointSupport
open Catalog

def test (v : Person) (a b r : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ a ∧ b) ∨ (v=«rav» ∧ r)

theorem criterion (a b r : Prop) (h : test «rav» a b r) :
    ¬test «rabbi-yochanan-b-napacha» a b r ↔ r ∧ (¬a ∨ ¬b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (a b r : Prop) :
    test «rabbi-yochanan-b-napacha» a b r ∧ ¬test «rav» a b r ↔ a ∧ b ∧ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.CartJointSupport
