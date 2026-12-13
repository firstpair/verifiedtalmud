import VerifiedTalmud.Catalog
/-! 25a:16–17. EXEGESIS The accompanying item in the portion set before Saul. Model only the three readings of the word in question. -/
namespace Talmud.SaulPortion
open Catalog

inductive Part where | thigh | tail | breast | cap deriving DecidableEq
def readings : List (Person × Part) := [(«rabbi-yochanan-b-napacha»,.tail),(«rabbi-elazar-b-pedat»,.breast),(«rabbi-shmuel-b-nahmani»,.cap)]
def serves (king sage : Person) (x : Part) :=
  king = «king-saul» ∧ (x = .thigh ∨ (sage,x) ∈ readings)

theorem shared (x : Part) :
    (serves «king-saul» «rabbi-yochanan-b-napacha» x ∧ serves «king-saul» «rabbi-elazar-b-pedat» x ∧ serves «king-saul» «rabbi-shmuel-b-nahmani» x) ↔ x = .thigh := by
  cases x <;> simp [serves,readings] <;> decide

theorem recover (p q : Person) (x : Part) (h : x ≠ .thigh)
    (a : serves «king-saul» p x) (b : serves «king-saul» q x) : p = q := by
  simp [serves,readings,h] at a b; grind

end Talmud.SaulPortion
