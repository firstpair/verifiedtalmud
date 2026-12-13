import VerifiedTalmud.Catalog

namespace Talmud.TerumaHalfShares
open Catalog

/- SOURCE: Ketubot 58a:5.
MODELING: Restrict to provision by a priest. Compare Rabbi Tarfon's stated all-teruma allocation with Rabbi Akiva's equal split, using exact integral shares. Both use an equal split outside the specified betrothal. These are model allocations rather than exhaustive permission sets. -/

def tarfon (p : Person) (total : Nat) (sacred : Nat) (ordinary : Nat) (priestDaughter : Prop) (betrothed : Prop) := p=«rabbi-tarfon» ∧ total=sacred+ordinary ∧ ((priestDaughter ∧ betrothed → ordinary=0) ∧ (¬(priestDaughter ∧ betrothed) → sacred=ordinary))

def akivaShare (p : Person) (total : Nat) (sacred : Nat) (ordinary : Nat) := p=Person.akiva ∧ total=sacred+ordinary ∧ sacred=ordinary

theorem agreementOnAllocations (total : Nat) (sacred : Nat) (ordinary : Nat) (priestDaughter : Prop) (betrothed : Prop) : tarfon «rabbi-tarfon» total sacred ordinary priestDaughter betrothed → (akivaShare Person.akiva total sacred ordinary ↔ ¬priestDaughter ∨ ¬betrothed ∨ total=0) := by
  unfold tarfon akivaShare at *
  grind

theorem sizeOfTheDifference (total : Nat) (s o a b : Nat) (d e : Prop) : tarfon «rabbi-tarfon» total s o d e → akivaShare Person.akiva total a b → s≠a → d ∧ e ∧ s=a+a ∧ total=2*(s-a) := by
  unfold tarfon akivaShare
  rintro ⟨_, h, hyes, hno⟩ ⟨_, h2, h3⟩ ne
  have spec : d ∧ e := by
    apply Classical.byContradiction
    intro hn
    have := hno hn
    omega
  have := hyes spec
  exact ⟨spec.1, spec.2, by omega, by omega⟩

end Talmud.TerumaHalfShares
