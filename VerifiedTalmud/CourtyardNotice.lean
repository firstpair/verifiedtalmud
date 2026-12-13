import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 3:8:2. The initial reconciliation separates the case in which the worker was seen from Hiyya’s case. Invitation raises a further question.
MODEL: Compare sight alone with sight or invitation as sufficient for damages. Leave exile out of account.
-/
namespace Talmud.CourtyardNotice
open Catalog

def liable (report : Person) (shared : Bool) (seen invited : Prop) :=
  report=«rabbi-yose-b-chanina» ∧ (seen ∨ (shared ∧ invited))

theorem separation (s i : Prop) :
    (liable «rabbi-yose-b-chanina» true s i ∧ ¬liable «rabbi-yose-b-chanina» false s i)
    ↔ i ∧ ¬s := by
  simp [liable]; grind

theorem necessary (s i : Prop) :
    (∀ b, liable «rabbi-yose-b-chanina» b s i) ↔ s := by
  simp [liable,Bool.forall_bool] <;> grind

end Talmud.CourtyardNotice
