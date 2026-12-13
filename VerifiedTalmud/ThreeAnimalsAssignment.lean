import VerifiedTalmud.Catalog
/-! 27a:1. Encode the three distinct fitness classes in Rabban Shimon ben Gamliel’s report. A valid assignment matches each required offering to its own class. -/
namespace Talmud.ThreeAnimalsAssignment
open Catalog

inductive Kind | sin | burnt | peace deriving DecidableEq
def fits (p : Person) (x y : Kind) := p = «rabban-shimon-b-gamliel-(ii)» ∧ x = y
def assignment (p : Person) (a b c : Kind) :=
  fits p .sin a ∧ fits p .burnt b ∧ fits p .peace c


theorem determined (a b c : Kind) :
    assignment «rabban-shimon-b-gamliel-(ii)» a b c ↔ a = .sin ∧ b = .burnt ∧ c = .peace := by simp [assignment, fits, eq_comm]

theorem swap (a b c : Kind) (h : assignment «rabban-shimon-b-gamliel-(ii)» a b c) :
    ¬assignment «rabban-shimon-b-gamliel-(ii)» b a c ∧ ¬assignment «rabban-shimon-b-gamliel-(ii)» c b a ∧ ¬assignment «rabban-shimon-b-gamliel-(ii)» a c b := by obtain ⟨rfl,rfl,rfl⟩ := (determined _ _ _).mp h; simp [assignment, fits]

end Talmud.ThreeAnimalsAssignment
