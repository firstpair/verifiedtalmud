import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:11:2. Rav Sheshet transmits Rav’s requirement of a lien on the particular cistern.
MODEL: Consider only the branch the conclusion locates within reach. Track application of this specific objection and distinguish an ordinary creditor. Do not infer the outcome of the contrasting outside case.
-/
namespace Talmud.CisternLienScope
open Catalog

def test (v w : Person) (l : Prop) (d r : Nat) := v=«rav-sheshet» ∧ w=«rav» ∧ (l ∧ d≤r)

theorem criterion (l : Prop) (d r : Nat) :
    (¬test «rav-sheshet» «rav» l d r ∧ test «rav-sheshet» «rav» True d r) ↔ ¬l ∧ d≤r := by
  simp [test,«rav-sheshet»,«rav»] at * <;> grind

theorem boundary (l : Prop) (d r k : Nat) (q : test «rav-sheshet» «rav» l d r) :
    test «rav-sheshet» «rav» l (d+k) r ↔ k≤r-d := by
  simp [test,«rav-sheshet»,«rav»] at * <;> grind

end Talmud.CisternLienScope
