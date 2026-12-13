import VerifiedTalmud.Catalog

namespace Talmud.TempleTables
open Catalog
set_option autoImplicit false

/-! Tamid 31b:7–11. Distinguish suitability from promotion.
Model only the three materials in the inventory. -/
inductive Material where | marble | silver | gold
  deriving DecidableEq

def rank : Material → Nat
  | .marble => 0
  | .silver => 1
  | .gold => 2

def route (entry inside exitTable : Material) :=
  rank entry ≤ rank inside ∧ rank inside ≤ rank exitTable

theorem golden_center (a b : Material) :
    route a .gold b ↔ b = .gold := by
  cases a <;> cases b <;> simp [route,rank]

theorem forced_upgrade (a b : Material) (different : a ≠ b) :
    route a .gold b ↔ b = .gold ∧ rank a < rank b := by
  cases a <;> cases b <;> simp [route,rank] at *

inductive Test where | splendor | preservation
def authority : Test → Option Person
  | .splendor => none
  | .preservation => some «rabbi-shmuel-b-yitzhak»

/-- Test the unrestricted demand for precious metal against
the heat objection on the work surfaces in question. -/
def passes (t : Test) (m : Material) :=
  match t with
  | .splendor => m ≠ Material.marble
  | .preservation => m = Material.marble

theorem tension (v : Test) (h : authority v = some «rabbi-shmuel-b-yitzhak») :
    ¬ ∃ m, passes v m ∧ passes .splendor m := by
  cases v <;> simp [authority,passes] at *

theorem inventory_bound (v : Test) (h : authority v = some «rabbi-shmuel-b-yitzhak»)
    (work : List Material) (safe : ∀ m ∈ work, passes v m) :
    work.count .marble = work.length := by
  cases v <;> simp [authority,passes] at *
  induction work with
  | nil => rfl
  | cons m ms ih =>
    simp at safe
    rw [safe.1]
    simp [ih safe.2]

theorem exact_reserve (m s g : Nat) (inventory : m + s + g = 13)
    (work : 8 + 1 ≤ m) (vesselsAndEntry : 2 ≤ s) (bread : 2 ≤ g) :
    m = 9 ∧ s = 2 ∧ g = 2 := by
  omega

end Talmud.TempleTables
