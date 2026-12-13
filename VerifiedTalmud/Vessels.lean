import VerifiedTalmud.Catalog

/-!
# Two vessels, Arakhin 10b:13–15

SOURCE: The baraita speaks of a cymbal and a mortar. Rav and Shmuel give
two readings of the comparison with gold. The text leaves the assignment
open. Rav Yosef transmits the joint valuation in a baraita. Rabbi Natan's
alternative concerns the number of vessels, not their valuation.

MODELING: Values are in arbitrary integral units with a common positive
gold benchmark, and the value of the pair is additive. This formalizes a
comparison, not a market price. No assumption of equal copper values in
the joint reading. We do not combine Rabbi Natan's count with these prices.
-/
namespace Talmud.Vessels
open Catalog

inductive Reading | each | together deriving DecidableEq
inductive Assignment | ravEach | shmuelEach

def view (a : Assignment) (p : Person) : Option Reading :=
  if p = rav then some (match a with | .ravEach => .each | .shmuelEach => .together)
  else if p = «shmuel-(amora)» then
    some (match a with | .ravEach => .together | .shmuelEach => .each)
  else none

def says (p : Person) (r : Reading) : Prop :=
  p = «rav-yosef-b-chiyya» ∧ r = .together

def fits (g c m : Nat) : Reading → Prop
  | .each => c = 2*g ∧ m = 2*g
  | .together => c + m = g

def endorses (a : Assignment) (p : Person) (g c m : Nat) : Prop :=
  ∃ r, view a p = some r ∧ fits g c m r

theorem both_iff_zero (g c m : Nat) :
    (fits g c m .each ∧ fits g c m .together) ↔ g = 0 ∧ c = 0 ∧ m = 0 := by
  simp only [fits]
  omega

theorem anonymous_pair (a : Assignment) (g c m : Nat) :
    (endorses a rav g c m ∨ endorses a «shmuel-(amora)» g c m) ↔
    (c = 2*g ∧ m = 2*g) ∨ c + m = g := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  cases a <;> simp [endorses, view, h, fits, or_comm]

theorem unique_speaker (a : Assignment) (g c m : Nat) (positive : 0 < g) :
    ¬ (endorses a rav g c m ∧ endorses a «shmuel-(amora)» g c m) := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  cases a <;> simp [endorses, view, h, fits] <;> omega

theorem totals (a : Assignment) (g n : Nat) :
    (∃ c m, (endorses a rav g c m ∨ endorses a «shmuel-(amora)» g c m) ∧
      c + m = n) ↔ n = g ∨ n = 4*g := by
  simp only [anonymous_pair]
  constructor
  · rintro ⟨c, m, h, hsum⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨0, n, Or.inr (Nat.zero_add _), Nat.zero_add _⟩
    · exact ⟨2*g, 2*g, Or.inl ⟨rfl,rfl⟩, by omega⟩

theorem yosef_agrees (a : Assignment) (g c m : Nat) (positive : 0 < g)
    (r : Reading) (report : says «rav-yosef-b-chiyya» r) (h : fits g c m r) :
    (endorses a rav g c m ↔ view a rav = some r) ∧
    (endorses a «shmuel-(amora)» g c m ↔ view a «shmuel-(amora)» = some r) := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  obtain ⟨_, rfl⟩ := report
  change c + m = g at h
  cases a <;> simp [endorses, view, ne, fits] <;> omega

/-- Even equal totals and agreement with Rav Yosef cannot identify the speaker. -/
theorem reporting_does_not_resolve (r : Reading) (h : says «rav-yosef-b-chiyya» r) :
    (∃ a, view a rav = some r ∧ view a «shmuel-(amora)» ≠ some r) ∧
    (∃ a, view a «shmuel-(amora)» = some r ∧ view a rav ≠ some r) := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨⟨.shmuelEach, rfl, by decide⟩, ⟨.ravEach, rfl, by decide⟩⟩

end Talmud.Vessels
