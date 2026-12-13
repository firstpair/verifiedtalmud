import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 6a:4. Rav Safra uses Rav Sheshet’s revocation rule to narrow the kind of judicial error.
MODEL: For the argument suppose error is established and either concerns an explicit teaching or discretionary judgment. Revocation is necessary for the former, without asserting its converse.
-/
namespace Talmud.JudicialErrorElimination
open Catalog

def test (v w : Person) (m d r : Prop) := v=«rav-safra» ∧ w=«rav-sheshet» ∧ ((m ∨ d) ∧ (m → r))

theorem criterion (m d r : Prop) (h : test «rav-safra» «rav-sheshet» m d r) (q : ¬r) :
    d ∧ ¬m := by
  simp [test,«rav-safra»,«rav-sheshet»] at * <;> grind

theorem boundary (d r : Prop) :
    test «rav-safra» «rav-sheshet» True d r ∧ test «rav-safra» «rav-sheshet» False d r ↔ d ∧ r := by
  simp [test,«rav-safra»,«rav-sheshet»] at * <;> grind

end Talmud.JudicialErrorElimination
