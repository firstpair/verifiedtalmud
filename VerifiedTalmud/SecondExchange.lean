import VerifiedTalmud.Catalog
/-! Jerusalem Avodah Zarah 5:1:8. SOURCE: distinguish a direct
exchange from a subsequent exchange. MODEL: partial function
for the first two stages, with no extrapolation to longer chains. -/
namespace Talmud.SecondExchange
open Catalog

def position (p : Person) (stage : Nat) : Option Bool :=
  if p≠«rabbi-yishmael-b-yose» then none else if stage=1 ∨ stage=2 then some true else none

def other (stage : Nat) : Option Bool :=
  if stage=1 then some true else if stage=2 then some false else none

theorem dispute (n : Nat) : position «rabbi-yishmael-b-yose» n ≠ other n ↔ n=2 := by
  by_cases a : n=1 <;> by_cases b : n=2 <;> simp [position,other,a,b]

theorem coverage (n : Nat) :
    (position «rabbi-yishmael-b-yose» n).isSome = true ↔ n=1 ∨ n=2 := by
  simp [position]

theorem negative (n : Nat) :
    other n=some false ↔ position «rabbi-yishmael-b-yose» n=some true ∧ n>1 := by
  simp [position,other]
  grind

theorem outside (n : Nat) (h : n>2) :
    position «rabbi-yishmael-b-yose» n = none ∧ other n=none := by
  simp [position,other,show n≠1 by omega,show n≠2 by omega]

theorem noUniform :
    ¬ ∃ b : Bool, ∀ n, position «rabbi-yishmael-b-yose» n = some true → other n=some b := by
  rintro ⟨b,h⟩
  have a := h 1 (by decide)
  have c := h 2 (by decide)
  simp [other] at a c
  grind

end Talmud.SecondExchange
