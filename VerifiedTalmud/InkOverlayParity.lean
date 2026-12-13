import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:4:4. Rabbi Yohanan and Resh Lakish distinguish writing in a matching medium from changing between black and red.
MODEL: Two media only. Consider separate overlays with no independent cause of liability.
-/
namespace Talmud.InkOverlayParity
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ (¬(a ↔ b))

theorem criterion (a b c : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» b c) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a c ∧ (a ↔ c) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a c) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b ↔ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» b c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.InkOverlayParity
