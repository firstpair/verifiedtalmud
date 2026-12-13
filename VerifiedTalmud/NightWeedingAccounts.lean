import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 55a:9-10. Rav Sheshet and Rav Ashi answer the nighttime objection by legal restriction or customary practice.
MODEL: Within Rava’s Galilee setting let l mean night work is legally available, c customary weeding and x an ordinary counterexample to choosing the thirteenth. Require availability and customary practice together.
-/
namespace Talmud.NightWeedingAccounts
open Catalog

def test (v : Person) (l c x : Prop) := (x ↔ l ∧ c) ∧ ((v=«rav-sheshet» ∧ ¬l) ∨ (v=«rav-ashi» ∧ l ∧ ¬c))

theorem criterion (l c x : Prop) (q : test «rav-sheshet» l c x ∨ test «rav-ashi» l c x) :
    ¬x ∧ (l → ¬c) := by
  simp [test,«rav-sheshet»,«rav-ashi»] at * <;> grind

theorem boundary (l c x : Prop) :
    test «rav-sheshet» l c x ∨ test «rav-ashi» l c x ↔ ¬x ∧ ¬(l ∧ c) := by
  simp [test,«rav-sheshet»,«rav-ashi»] at * <;> grind

end Talmud.NightWeedingAccounts
