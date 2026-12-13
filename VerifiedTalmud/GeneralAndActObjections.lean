import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 63a:18-19. Rav Dimi’s report of Rabbi Elazar excludes the verbal cases and the discussion raises the separate objection of a general prohibition.
MODEL: Compare an act-only screen with one that also rejects a general prohibition. This models the objection, not a final sanction.
-/
namespace Talmud.GeneralAndActObjections
open Catalog

def test (v w : Person) (a g q : Prop) := v=«rav-dimi» ∧ w=«rabbi-elazar-b-pedat» ∧ (a ∧ (q → ¬g))

theorem criterion (a g : Prop) :
    test «rav-dimi» «rabbi-elazar-b-pedat» a g False ∧ ¬test «rav-dimi» «rabbi-elazar-b-pedat» a g True ↔ a ∧ g := by
  simp [test,«rav-dimi»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (g q : Prop) :
    (test «rav-dimi» «rabbi-elazar-b-pedat» True g q ∧ ¬test «rav-dimi» «rabbi-elazar-b-pedat» False g q) ↔ ¬q ∨ ¬g := by
  simp [test,«rav-dimi»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.GeneralAndActObjections
