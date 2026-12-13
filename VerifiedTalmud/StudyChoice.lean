import VerifiedTalmud.Catalog
/-! Niddah 14b:4–9. SOURCE: Rabbi Yishmael offers two rulings.
MODEL: encode his objection and Hama's reason for asking for Rabbi's
ruling. The preference is restricted to this inquiry. -/
namespace Talmud.StudyChoice
open Catalog

def prefers (p q : Person) :=
  (p = «rabbi-hama-b-bisa» ∧ q = «rabi») ∨ (p = «rabbi-yishmael-b-yose» ∧ q = «rabbi-yose-b-chalafta»)

def outcome (q : Person) (impure : Bool) :=
  (q = «rabi» ∧ impure = true) ∨ (q = «rabbi-yose-b-chalafta» ∧ impure = false)

def hears (p : Person) (b : Bool) := ∃ q, prefers p q ∧ outcome q b

theorem requested (b : Bool) : hears «rabbi-hama-b-bisa» b ↔ b = true := by
  have a : «rabbi-hama-b-bisa» ≠ «rabbi-yishmael-b-yose» := by decide
  have c : «rabi» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [hears,prefers,outcome,a,c]

theorem objection (b : Bool) : hears «rabbi-yishmael-b-yose» b ↔ b = false := by
  have a : «rabbi-yishmael-b-yose» ≠ «rabbi-hama-b-bisa» := by decide
  have c : «rabbi-yose-b-chalafta» ≠ «rabi» := by decide
  simp [hears,prefers,outcome,a,c]

theorem separates (b : Bool) : hears «rabbi-hama-b-bisa» b ↔ ¬hears «rabbi-yishmael-b-yose» b := by
  rw [requested,objection]
  cases b <;> simp

theorem speakers : outcome «rabi» true ∧ outcome «rabbi-yose-b-chalafta» false ∧ ¬outcome «rabbi-yose-b-chalafta» true := by
  unfold outcome
  decide

end Talmud.StudyChoice
