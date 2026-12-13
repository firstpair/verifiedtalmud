import VerifiedTalmud.Catalog
/-! 1:3:6. VARIANT The anonymous account stops at nearly tilting the lamp. Nathan reports that Yishmael actually tilted it and made a note. -/
namespace Talmud.LampRecord
open Catalog

inductive Action where | near | actual deriving DecidableEq
def accounts : List (Option Person × Person × Action) :=
  [(none,«rabbi-yishmael-b-elisha»,.near),(some «rabbi-natan-habavli»,«rabbi-yishmael-b-elisha»,.actual)]

theorem identify (p : Option Person) (who : Person) :
    (p,who,Action.actual) ∈ accounts ↔ p = some «rabbi-natan-habavli» ∧ who = «rabbi-yishmael-b-elisha» := by simp [accounts]

theorem sameSubject (a : Action) (p : Option Person) (who : Person)
    (h : (p,who,a) ∈ accounts) : who = «rabbi-yishmael-b-elisha» ∧ (a = .near ↔ p = none) := by
  simp [accounts] at h; rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

end Talmud.LampRecord
