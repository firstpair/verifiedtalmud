import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 70b:4. Rabbi Yohanan and Rabbi Elazar report differing scopes for Rabbi Meir’s ruling.
MODEL: Compare two otherwise eligible birds in the disputed class. A flag means unblemished. Test purity for both, without extrapolation to the subsequent question about a goat.
-/
namespace Talmud.BirdBlemishPair
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ a ∧ b ∨ v=«rabbi-elazar-b-pedat»

theorem criterion (a b : Prop) :
    test «rabbi-elazar-b-pedat» a b ∧ ¬test «rabbi-yochanan-b-napacha» a b ↔ ¬a ∨ ¬b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yochanan-b-napacha» True b ∧ test «rabbi-yochanan-b-napacha» a True ↔ test «rabbi-yochanan-b-napacha» a b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.BirdBlemishPair
