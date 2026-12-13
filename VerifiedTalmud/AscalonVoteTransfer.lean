import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:3:4. Rabbi Yishmael ben Yose joins a purity vote based on Pinḥas ben Yair’s testimony, then withdraws from a vote on tithe exemption.
MODEL: Separate support for purity from willingness to approve exemption. Withdrawing is not a vote against exemption. Test a proposed automatic transfer.
-/
namespace Talmud.AscalonVoteTransfer
open Catalog

def test (v : Person) (witness : Person) (pure supportsExemption automatic : Prop) := v=«rabbi-yishmael-b-yose» ∧ witness=«rabbi-pinchas-b-yair» ∧ pure ∧ (automatic → (pure → supportsExemption))

theorem criterion (p a : Prop) :
    test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p False a ↔ p ∧ ¬a := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-pinchas-b-yair»] at * <;> grind

theorem boundary (p : Prop) :
    test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p True False ∧ test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p False False ↔ p := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-pinchas-b-yair»] at * <;> grind

end Talmud.AscalonVoteTransfer
