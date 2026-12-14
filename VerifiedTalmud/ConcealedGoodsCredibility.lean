import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 46b:1-3. Rav Huna bar Avin’s customary lending distinction is cited amid qualifications on concealed items.
MODEL: Combine the successive qualifications of the immediate argument. Track ordinary sale, usual concealment, private habits, a borrowing defense by the owner and a lendable object. Do not treat the report as independently listing every condition.
-/
namespace Talmud.ConcealedGoodsCredibility
open Catalog

def test (v : Person) (s c p a l : Prop) := v=«rav-huna-b-avin» ∧ (¬s ∧ ¬c ∧ ¬p ∧ a ∧ l)

theorem criterion (s c p a l : Prop) (h : test «rav-huna-b-avin» s c p a l) :
    l ∧ a ∧ ¬test «rav-huna-b-avin» s c True a l ∧ ¬test «rav-huna-b-avin» s c p False l := by
  simp [test] at * <;> grind

theorem boundary (s c p : Prop) :
    test «rav-huna-b-avin» s c p True True ↔ ¬(s ∨ c ∨ p) := by
  simp [test] at * <;> grind

end Talmud.ConcealedGoodsCredibility
