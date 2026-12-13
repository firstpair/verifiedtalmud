import VerifiedTalmud.Catalog
/-! 17a:5–6. Distinguish Hillel’s initial position, participation in the joint decree, and public acceptance. The students are a later collective stage. -/
namespace Talmud.GrapeDecree
open Catalog

def pair (p : Person) := p = «hillel» ∨ p = «shammai»
def initial (p : Person) := p = «shammai»
def received (p : Person) (students : Bool) := pair p ∧ students = true

theorem joins (p : Person) :
    pair p ∧ ¬ initial p ↔ p = «hillel» := by
  have h : «hillel» ≠ «shammai» := by decide
  unfold pair initial
  grind

theorem together (later : Bool) :
    received «hillel» later ∧ received «shammai» later ↔ later = true := by
  simp [received,pair]

theorem stages : initial «shammai» ∧ ¬ received «shammai» false ∧ ¬ initial «hillel» ∧ received «hillel» true := by
  unfold received initial pair
  decide

end Talmud.GrapeDecree
