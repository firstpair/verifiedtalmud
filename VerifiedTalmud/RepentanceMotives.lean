import VerifiedTalmud.Catalog
/-! 86b:3. RECONCILIATION Interpret the two sayings of Resh Lakish by distinguishing repentance from love and repentance from fear. -/
namespace Talmud.RepentanceMotives
open Catalog

inductive Result where | error | merit deriving DecidableEq
def reading (speaker : Person) (love : Bool) (outcome : Result) :=
  speaker = «rabbi-shimon-b-lakish» ∧ ((love = true ∧ outcome = .merit) ∨ (love = false ∧ outcome = .error))

theorem cannotCoincide (a b : Bool) (h : reading «rabbi-shimon-b-lakish» a .merit) (k : reading «rabbi-shimon-b-lakish» b .error) :
    a ≠ b := by simp [reading] at *; simp [h,k]

theorem infer (r : Result) (a b : Bool) (h : reading «rabbi-shimon-b-lakish» a r) (k : reading «rabbi-shimon-b-lakish» b r) :
    a = b := by cases r <;> simp [reading] at h k <;> simp [h,k]

theorem compatible : ∃ a b, reading «rabbi-shimon-b-lakish» a .merit ∧ reading «rabbi-shimon-b-lakish» b .error := by
  exact ⟨true,false,by unfold reading; decide,by unfold reading; decide⟩

end Talmud.RepentanceMotives
