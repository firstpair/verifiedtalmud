import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:3. Rav Huna transmits Rav’s exemption once the claimant accepted the oath and witnesses later appeared.
MODEL: Track the claim to a mina supported by witnesses, with the oath already accepted or not. Test the effect of this bar alone in the proposed interpretation of acquisition.
-/
namespace Talmud.AcceptedOathWitnesses
open Catalog

def test (v w : Person) (a e : Prop) := v=«rav-huna» ∧ w=«rav» ∧ (e ∧ ¬a)

theorem criterion (a e : Prop) :
    (¬test «rav-huna» «rav» a e ∧ test «rav-huna» «rav» False e) ↔ a ∧ e := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (a e : Prop) :
    (test «rav-huna» «rav» a e ↔ test «rav-huna» «rav» a (¬e)) ↔ a := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.AcceptedOathWitnesses
