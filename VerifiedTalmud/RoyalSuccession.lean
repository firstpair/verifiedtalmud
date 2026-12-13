import VerifiedTalmud.Catalog
/-! Zevachim 102a:14–17. Separate being king, retaining the
kingship, and passing it to a son. The two answers to the objection about
Saul are alternative arguments, not cumulative historical assertions. -/
namespace Talmud.RoyalSuccession
open Catalog

def king (p : Person) := p = «moses» ∨ p = «king-saul»
def heir (p q : Person) := p = «king-saul» ∧ q = «ish-bosheth»
def objection (p : Person) (stands : Prop) := king p ∧ stands ∧ ¬∃ q, heir p q
theorem sole (x : Person) : heir «king-saul» x ↔ x = «ish-bosheth» := by simp [heir]
theorem distinction : king «moses» ∧ ¬∃ q, heir «moses» q := by
  simp [king,heir,show «moses» ≠ «king-saul» by decide]
theorem replyBySon (s : Prop) : ¬objection «king-saul» s := by
  intro h
  exact h.2.2 ⟨«ish-bosheth», rfl, rfl⟩
theorem replyByLoss (retained transmitted : Person → Prop) :
    (king «king-saul» ∧ retained «king-saul» ∧ ¬transmitted «king-saul») ↔
    ¬(¬retained «king-saul» ∨ transmitted «king-saul») := by
  simp [king]

end Talmud.RoyalSuccession
