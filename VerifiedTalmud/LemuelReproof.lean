import VerifiedTalmud.Catalog
/-! Sanhedrin 70b:2–6. Lemuel is read as Solomon. Distinguish
the speaker of the admission from the two figures used to expound it. -/
namespace Talmud.LemuelReproof
open Catalog

def speaker (p : Person) := if p = «lemuel» then «king-solomon» else p
def allusion (p q : Person) := speaker p = «king-solomon» ∧ (q = «noah» ∨ q = «adam»)
theorem referents (q : Person) : allusion «lemuel» q ↔ q = «noah» ∨ q = «adam» := by
  simp [allusion,speaker]
theorem speakerOf (p : Person) : allusion p «noah» ↔ p = «lemuel» ∨ p = «king-solomon» := by
  simp [allusion,speaker]
  grind
theorem noSelf (p : Person) (h : allusion «lemuel» p) : p ≠ «king-solomon» := by
  rcases (referents p).mp h with rfl|rfl <;> decide
theorem both (p : Person) : allusion p «noah» ↔ allusion p «adam» := by simp [allusion]

end Talmud.LemuelReproof
