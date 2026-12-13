import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 37a:2. Rav Hama bar Gurya reports Rav’s distinction between the inside and the top, which need not govern the opening clause.
MODEL: Record the objection as a constraint. The distinction requires returning wherever it attaches. Let o mean attachment to the opening and r its interpretation as returning. The closing already specifies returning. Assume the top is allowed and the inside excluded.
-/
namespace Talmud.StoveClausePlacement
open Catalog

def test (v w : Person) (o r t d : Prop) := v=«rav-hama-b-gurya» ∧ w=«rav» ∧ ((o → r) ∧ t ∧ ¬d)

theorem criterion (o r t d : Prop) (q : test «rav-hama-b-gurya» «rav» o r t d) (k : ¬r) :
    ¬o ∧ test «rav-hama-b-gurya» «rav» o True t d := by
  simp [test,«rav-hama-b-gurya»,«rav»] at * <;> grind

theorem boundary (o t d : Prop) :
    test «rav-hama-b-gurya» «rav» o True t d ∧ test «rav-hama-b-gurya» «rav» o False t d ↔ ¬o ∧ t ∧ ¬d := by
  simp [test,«rav-hama-b-gurya»,«rav»] at * <;> grind

end Talmud.StoveClausePlacement
