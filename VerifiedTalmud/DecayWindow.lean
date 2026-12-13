import VerifiedTalmud.Catalog

namespace Talmud.DecayWindow
open Catalog

/- SOURCE: Bekhorot 23b:2–3.
MODELING: Initially edible matter only. Use the first failing time for each fitness threshold. -/

def persists (p : Person) (severe : Prop) (human dog t : Nat) :=
  (p = «bar-padda» ∧ ((severe ∧ t < human) ∨ (¬ severe ∧ t < dog))) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ t < dog)

theorem gap (s : Prop) (h d t : Nat) :
    (persists «rabbi-yochanan-b-napacha» s h d t ∧ ¬ persists «bar-padda» s h d t) ↔
    s ∧ h ≤ t ∧ t < d := by
  have ne : «bar-padda» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [persists,ne,Ne.symm ne]
  <;> grind

theorem equalClocks (h d : Nat) (ord : h ≤ d) :
    (∀ t, persists «rabbi-yochanan-b-napacha» True h d t ↔
      persists «bar-padda» True h d t) ↔ h = d := by
  constructor
  · intro e
    by_cases sep : h < d
    · have k := (gap True h d h).mpr ⟨trivial,Nat.le_refl _,sep⟩
      exact False.elim (k.2 ((e h).mp k.1))
    · omega
  · rintro rfl
    have ne : «bar-padda» ≠ «rabbi-yochanan-b-napacha» := by decide
    simp [persists,ne,Ne.symm ne]

end Talmud.DecayWindow
