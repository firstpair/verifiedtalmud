import VerifiedTalmud.Catalog

namespace Talmud.TabletReadings
open Catalog
set_option autoImplicit false

/-! Sotah 8:3:11. Counts of principal inscriptions on one
tablet. Do not equate counts of written occurrences with counts
of distinct commandments or with the intervening details. -/
inductive Report where | divided | both | double | fourfold
  deriving DecidableEq

def speaker : Report → Option Person
  | .divided => some «rabbi-hananiah-b-gamaliel»
  | .both => none
  | .double => some «shimon-bar-yochai»
  | .fourfold => some «rebbi-simai»

def primary : Report → Nat
  | .divided => 5
  | .both => 10
  | .double => 20
  | .fourfold => 40

/-- A complete block is ten entries. This is only a test of
numerical capacity, not a claim about the order of the words. -/
theorem whole_blocks (r : Report) :
    (∃ k, primary r = 10*k) ↔ speaker r ≠ some «rabbi-hananiah-b-gamaliel» := by
  cases r <;> simp [primary,speaker,«rabbi-hananiah-b-gamaliel»,«shimon-bar-yochai»,«rebbi-simai»]
  all_goals first | omega | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨4,rfl⟩

theorem no_repetition (r : Report) :
    2 * primary r = 10 ↔ speaker r = some «rabbi-hananiah-b-gamaliel» := by
  cases r <;> decide

theorem exact_double (r : Report) (k : Nat) (blocks : primary r = 10*k)
    (two : 1 < k) (below : k < 4) :
    speaker r = some «shimon-bar-yochai» ∧ k = 2 := by
  cases r <;> simp [primary] at blocks <;> try omega
  exact ⟨rfl, by omega⟩

theorem four_equal_sides (r : Report) (n : Nat) :
    (primary r = 4*n ∧ 10 ≤ n) ↔ speaker r = some «rebbi-simai» ∧ n = 10 := by
  cases r <;> simp [primary,speaker,«rabbi-hananiah-b-gamaliel»,«shimon-bar-yochai»,«rebbi-simai»] <;> omega

/-- MODELING: If all occurrences are read in one sequence on
each tablet, how many intervening spaces are there? -/
def spaces (r : Report) := 2 * (primary r - 1)

theorem two_tablet_gap (r : Report) :
    spaces r + 1 = (2 * primary r) - 1 := by
  cases r <;> decide

theorem principal_vs_details (r : Report) (extra : Nat) :
    (2 * primary r + extra ≥ 4 * primary r) ↔ spaces r + 2 ≤ extra := by
  have k := two_tablet_gap r
  have p : 0 < primary r := by cases r <;> decide
  omega

theorem observations_insufficient :
    ¬ ∃ identify : Nat → Report, ∀ r extra,
      spaces r ≤ extra → identify (2 * primary r + extra) = r := by
  rintro ⟨f,h⟩
  have a := h .divided 30 (by decide)
  have b := h .both 20 (by decide)
  exact (by decide : Report.divided ≠ .both) (a.symm.trans b)

end Talmud.TabletReadings
