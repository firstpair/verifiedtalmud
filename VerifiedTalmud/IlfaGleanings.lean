import VerifiedTalmud.Catalog
/-! Temurah 25a:9–11. DISPUTE: simultaneous leket and hefker. MODEL:
restrict to eligibility of poor and wealthy claimants. Abaye gives priority to
the divine rule at the instant in question. -/
namespace Talmud.IlfaGleanings
open Catalog

inductive Status where | gleanings | ownerless deriving DecidableEq
open Status

def eligible (s : Status) (poor : Bool) := poor = true ∨ s = ownerless
def reading (p : Person) (s : Status) :=
  p = «ilfa» ∨ (p = «abaye» ∧ s = gleanings)

theorem inclusion (b : Bool) (_ : eligible gleanings b) : eligible ownerless b :=
  .inr rfl

theorem distinguishes (b : Bool) :
    (eligible ownerless b ∧ ¬eligible gleanings b) ↔ b = false := by
  cases b <;> simp [eligible]

theorem agreement (s : Status) (_ : reading «ilfa» s) : eligible s true :=
  .inl rfl

theorem witness (s : Status) : (reading «ilfa» s ∧ eligible s false) ↔ s = ownerless := by
  simp [reading, eligible]

theorem resolution (s : Status) (h : reading «abaye» s) :
    reading «ilfa» s ∧ eligible s true ∧ ¬eligible s false := by
  have ne : «abaye» ≠ «ilfa» := by decide
  have e := (h.resolve_left ne).2
  simp [reading, eligible, e]

end Talmud.IlfaGleanings
