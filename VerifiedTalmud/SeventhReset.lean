import VerifiedTalmud.Catalog

namespace Talmud.SeventhReset
open Catalog

/- SOURCE: Keritot 2b:8–12.
MODELING: Represent each recurrence by its day within the new purification cycle. The opportunity for an additional offering begins on day eight. Model recurrences after the relevant act on that day. -/

def renewed (p : Person) (d : Nat) :=
  (p = «rabbi-yose-b-yehudah» ∧ 7 ≤ d) ∨ (p = rabi ∧ 8 ≤ d)

def shares (p : Person) (d : Nat) := renewed p d ∧ d < 8

theorem onlyDay (p : Person) (d : Nat) :
    shares p d ↔ p = «rabbi-yose-b-yehudah» ∧ d = 7 := by
  unfold shares renewed
  grind

theorem noWindow (d : Nat) :
    ¬ shares rabi d ∧ (shares «rabbi-yose-b-yehudah» d ↔ d=7) := by
  have ne : rabi ≠ «rabbi-yose-b-yehudah» := by decide
  simp [onlyDay,ne]

theorem everyCycle (n : Nat) (pos : 0 < n) (d : Fin n → Nat) (p : Person) :
    (∀ i, shares p (d i)) ↔ p = «rabbi-yose-b-yehudah» ∧ ∀ i, d i = 7 := by
  simp only [onlyDay]
  exact ⟨fun h => ⟨(h ⟨0,pos⟩).1,fun i => (h i).2⟩,fun h i => ⟨h.1,h.2 i⟩⟩

end Talmud.SeventhReset
