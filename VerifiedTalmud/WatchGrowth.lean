import VerifiedTalmud.Catalog

namespace Talmud.WatchGrowth
open Catalog

/- SOURCE: Taanit 27a:7–11.
MODELING: Compare Rav’s report through Hama with the rival baraita. The endpoint is twenty-four in both. Samuel’s intermediate count belongs to the first report alone. -/

def stage (founder : Person) (n : Nat) :=
  (founder = «moses» ∧ n=8) ∨ (founder = «samuel-(prophet)» ∧ n=16) ∨ (founder = «king-david» ∧ n=24)
def start (speaker : Person) (n : Nat) :=
  (speaker = «rav-hama-b-gurya» ∧ n=8)

theorem equalSteps (x y z : Nat) (a : stage «moses» x) (b : stage «samuel-(prophet)» y)
    (c : stage «king-david» z) : y-x=z-y ∧ z=3*x := by
  have f : «moses» ≠ «samuel-(prophet)» := by decide
  have g : «moses» ≠ «king-david» := by decide
  have h : «samuel-(prophet)» ≠ «king-david» := by decide
  simp [stage,f,g,h,Ne.symm f,Ne.symm g,Ne.symm h] at *
  omega

theorem staticBranch (n : Nat) (h : start «rav-hama-b-gurya» n) (x : Nat)
    (equal : x+x=n) : x ≠ 8 ∧ 2*x=8 := by
  simp [start] at h
  omega

def pairedStart (n : Nat) (fixed : Bool) :=
  ∃ x, x+x=n ∧ ((fixed=true ∧ x=8) ∨ (fixed=false ∧ 2*x=8))

theorem resolves (n : Nat) (fixed : Bool) (h : pairedStart n fixed) :
    (start «rav-hama-b-gurya» n ↔ fixed=false) ∧ (fixed=true ↔ n=16) := by
  obtain ⟨x,a,b⟩ := h
  simp only [start, true_and]
  cases fixed <;> simp at b ⊢ <;> omega

end Talmud.WatchGrowth
