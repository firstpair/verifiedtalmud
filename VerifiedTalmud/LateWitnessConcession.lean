import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 5b:12. Rava invokes Rabban Yohanan ben Zakkai’s concession for witnesses from minha onward.
MODEL: Use a one-directional implication to two sacred days. The model does not rule on earlier testimony or independently infer the egg prohibition.
-/
namespace Talmud.LateWitnessConcession
open Catalog

def test (v w : Person) (a b : Prop) (m t : Nat) := v=«rava» ∧ w=«rabban-yochanan-b-zakkai» ∧ (m≤t → a ∧ b)

theorem criterion (a b : Prop) (m t : Nat) (h : ¬a ∨ ¬b) :
    test «rava» «rabban-yochanan-b-zakkai» a b m t ↔ t<m := by
  simp [test,«rava»,«rabban-yochanan-b-zakkai»] at * <;> grind

theorem boundary (a b : Prop) (m t u : Nat) :
    test «rava» «rabban-yochanan-b-zakkai» a b m t ∧ ¬test «rava» «rabban-yochanan-b-zakkai» a b m u ↔ t<m ∧ m≤u ∧ ¬(a ∧ b) := by
  simp [test,«rava»,«rabban-yochanan-b-zakkai»] at * <;> grind

end Talmud.LateWitnessConcession
