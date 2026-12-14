import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:1:13. Rabbi Yannai allows a priest’s passage to see a king and Rabbi Yohanan commends seeing rulers for later comparison.
MODEL: Test the path to the comparison where passage needs no dispensation or uses the stated one. A mere duty to see does not itself supply access.
-/
namespace Talmud.RoyalViewingException
open Catalog

def test (v w : Person) (i d a : Prop) := v=«rabbi-yannai» ∧ w=«rabbi-yochanan-b-napacha» ∧ (d ∧ (¬i ∨ a))

theorem criterion (i d : Prop) :
    test «rabbi-yannai» «rabbi-yochanan-b-napacha» i d True ∧ ¬test «rabbi-yannai» «rabbi-yochanan-b-napacha» i d False ↔ i ∧ d := by
  simp [test,«rabbi-yannai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d a : Prop) :
    test «rabbi-yannai» «rabbi-yochanan-b-napacha» True d a ∧ test «rabbi-yannai» «rabbi-yochanan-b-napacha» False d a ↔ d ∧ a := by
  simp [test,«rabbi-yannai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RoyalViewingException
