import VerifiedTalmud.Catalog
/-! Kiddushin 81a:11–12. The narrative changes both the form of address and the number of lifters. Keep the two episodes separate. -/
namespace Talmud.LadderWitness
open Catalog

def full : List String := ["רב", "עמרם", "חסידא"]
def short : List String := ["רב", "עמרם"]

def mention (p : Person) (name : List String) := p = «rav-amram-the-pious» ∧ (name = full ∨ name = short)
theorem epithet (p : Person) (w : List String) (h : mention p w) :
    p = «rav-amram-the-pious» ∧ w.take 2 = short ∧ (w.length = 3 ↔ w = full) := by
  rcases h with ⟨rfl,rfl|rfl⟩ <;> decide
theorem noFixedThreshold (p : Person) (can : Nat → Prop)
    (who : mention p short) (one : can 1) (ten : ¬ can 10) :
    p = «rav-amram-the-pious» ∧ ¬ ∃ n : Nat, ∀ k, can k ↔ n ≤ k := by
  refine ⟨who.1, ?_⟩
  rintro ⟨n,h⟩
  exact ten ((h 10).mpr (Nat.le_trans ((h 1).mp one) (by decide)))

end Talmud.LadderWitness
