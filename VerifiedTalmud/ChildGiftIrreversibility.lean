import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46b:9. Rabbi Zeira warns that the child can receive the lulav but cannot transfer ownership back.
MODEL: Start with the adult owner and consider only the outright gift and a proposed return, with return capacity c and completed attempt r. Actual child capacity is false. Test ownership at first-day use.
-/
namespace Talmud.ChildGiftIrreversibility
open Catalog

def test (v : Person) (g r c : Prop) := v=«rav-zera» ∧ (¬g ∨ r ∧ c)

theorem criterion (g r : Prop) :
    test «rav-zera» g r True ∧ ¬test «rav-zera» g r False ↔ g ∧ r := by
  simp [test] at * <;> grind

theorem boundary (g r : Prop) (q : test «rav-zera» g r False) :
    test «rav-zera» g False False ∧ test «rav-zera» g True False ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.ChildGiftIrreversibility
