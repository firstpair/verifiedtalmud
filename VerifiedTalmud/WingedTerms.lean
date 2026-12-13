import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 139b:18. Isaac contrasts עוף and צפור at 139b:16. Both readings account for the verse, but disagree on which word includes nonkosher birds. Genesis provides the repeated objection at 139b:19.
MODEL: disjoint categories restricted to the birds and grasshoppers in the exchange.
-/
namespace Talmud.WingedTerms
open Catalog

def narrow (v : Person) (bird kosher : Prop) :=
  v = «rabbi-yitzhak» ∧ bird ∧ kosher

def wing (bird kosher hopper : Prop) := (bird ∧ ¬kosher) ∨ hopper

theorem coverage (b k h : Prop) :
    (narrow «rabbi-yitzhak» b k ∨ wing b k h) ↔ (b ∨ h) := by
  simp [narrow,wing]
  grind

theorem assignment (b k h : Prop) (exclusive : b → ¬h) :
    (b ∧ ¬narrow «rabbi-yitzhak» b k) ↔ (wing b k h ∧ ¬h) := by
  simp [narrow,wing]
  grind

theorem repeatedCoverage {α : Type} (bird kosher hopper : α → Prop) :
    (∀ i, narrow «rabbi-yitzhak» (bird i) (kosher i) ∨ wing (bird i) (kosher i) (hopper i)) ↔
    ∀ i, bird i ∨ hopper i := by
  simp only [coverage]

end Talmud.WingedTerms
