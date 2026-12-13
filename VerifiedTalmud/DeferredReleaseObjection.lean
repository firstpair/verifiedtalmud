import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 92b:8-10. Reish Lakish proposes Rabbi Akiva as an alternative attribution and the Gemara invokes his recognition of future acquisitions.
MODEL: Test that proposal for a deferred betrothal after release. Assume present eligibility or an applicable future transfer with eventual eligibility suffices. The result is an objection conditional on that extension.
-/
namespace Talmud.DeferredReleaseObjection
open Catalog

def test (v w : Person) (p f e : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-akiva» ∧ (¬(p ∨ f ∧ e))

theorem criterion (f e : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-akiva» False f e ↔ ¬f ∨ ¬e := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (p f e : Prop) (h : test «rabbi-shimon-b-lakish» «rabbi-akiva» p f e) :
    ¬p ∧ (¬test «rabbi-shimon-b-lakish» «rabbi-akiva» p True e ↔ e) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.DeferredReleaseObjection
