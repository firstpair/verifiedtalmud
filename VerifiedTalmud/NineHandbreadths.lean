import VerifiedTalmud.Catalog
/-! 10a:15. DISPUTE The first digger reached nine handbreadths and the second completed ten. Model the assignments of responsibility, not the amount paid. -/
namespace Talmud.NineHandbreadths
open Catalog

inductive Digger where | first | second deriving DecidableEq
def responsible (p : Person) (death : Bool) (d : Digger) :=
  d = .second ∨ (p = «rabi» ∧ death = false)

theorem exception (p : Person) (e : p ≠ «rabi») (b : Bool) (d : Digger) :
    (responsible «rabi» b d ∧ ¬responsible p b d) ↔ b = false ∧ d = .first := by
  cases b <;> cases d <;> simp [responsible,e]

theorem both (b : Bool) : (∀ d, responsible «rabi» b d) ↔ b = false := by
  constructor
  · intro h; simpa [responsible] using h .first
  · intro h d; exact Or.inr ⟨rfl,h⟩

end Talmud.NineHandbreadths
