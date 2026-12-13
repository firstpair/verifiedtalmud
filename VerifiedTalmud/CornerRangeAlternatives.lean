import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 53a:2. Rabbi Yohanan and Rabbi Elazar are paired without assignment in a dispute over exact corner versus adjacent cubit.
MODEL: Let distance be unsigned from the corner and u units one cubit. The flag selects the wider reading without assigning the speaker.
-/
namespace Talmud.CornerRangeAlternatives
open Catalog

def test (v w : Person) (b : Prop) (x u : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-pedat» ∧ ((b ∧ x≤u) ∨ x=0)

theorem criterion (x u : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» True x u ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» False x u ↔ 0<x ∧ x≤u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (b : Prop) (x u y : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» b x u) (q : y≤x) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» b y u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.CornerRangeAlternatives
