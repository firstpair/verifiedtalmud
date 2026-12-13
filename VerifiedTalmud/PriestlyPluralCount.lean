import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:4:4. Ulla bar Yishmael reports Rabbi Elazar’s reading of three plural expressions as pairs.
MODEL: Assume separate contributions to the count. Test what reaches the implied minimum without identifying six with the entire procession.
-/
namespace Talmud.PriestlyPluralCount
open Catalog

def test (v w : Person) (a b c : Nat) := v=«ulla-bar-yishmael» ∧ w=«rabbi-elazar-b-pedat» ∧ (2≤a ∧ 2≤b ∧ 2≤c)

theorem criterion (a b c : Nat) (h : test «ulla-bar-yishmael» «rabbi-elazar-b-pedat» a b c) :
    6≤a+b+c ∧ (a+b+c=6 ↔ a=2 ∧ b=2 ∧ c=2) := by
  simp [test,«ulla-bar-yishmael»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «ulla-bar-yishmael» «rabbi-elazar-b-pedat» a b c) :
    a+b+c-6=(a-2)+(b-2)+(c-2) := by
  simp [test,«ulla-bar-yishmael»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.PriestlyPluralCount
