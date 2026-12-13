import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 159a:8-9. Rav Naḥman permits others to authenticate the new son-in-law’s earlier signature even without prior court recognition.
MODEL: Count only otherwise sufficient external groups, leaving the signatory himself ineligible.
-/
namespace Talmud.SignatureAfterMarriage
open Catalog

def test (v : Person) (external : Prop) := v=«rav-nachman-b-yaakov» ∧ external

theorem contrast (e p : Prop) :
    (test «rav-nachman-b-yaakov» e ∧ ¬(e ∧ p)) ↔ e ∧ ¬p := by
  simp [test] at * <;> grind

theorem replacement (e x : Prop) :
    (test «rav-nachman-b-yaakov» (e ∨ x) ∧ ¬test «rav-nachman-b-yaakov» e) ↔ ¬e ∧ x := by
  simp [test] at * <;> grind

end Talmud.SignatureAfterMarriage
