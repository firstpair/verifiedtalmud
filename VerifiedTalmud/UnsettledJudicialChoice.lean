import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 6a:5. Rav Pappa distinguishes a discretionary mistake in a two-way controversy with no settled ruling but prevailing practice.
MODEL: Use independent flags for an explicit ruling and for the two possible sides of practice and judicial choice. Assume practice clearly favors one side.
-/
namespace Talmud.UnsettledJudicialChoice
open Catalog

def test (v : Person) (r p c : Prop) := v=«rav-pappa» ∧ (¬r ∧ ¬(p ↔ c))

theorem criterion (r p c : Prop) :
    (test «rav-pappa» r p c ∨ test «rav-pappa» r p (¬c)) ↔ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r p c q : Prop) (h : test «rav-pappa» r p c) :
    test «rav-pappa» r q (¬c) ↔ (q ↔ ¬p) := by
  simp [test] at * <;> grind

end Talmud.UnsettledJudicialChoice
