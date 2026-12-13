import VerifiedTalmud.Catalog

namespace Talmud.LayeredRoof
open Catalog

/- SOURCE: Sukkah 22a:4.
MODELING: Upper width and vertical separation share an arbitrary positive unit per handbreadth. Assume all requirements except this joining test. -/

def linked (p : Person) (u gap width : Nat) :=
  (p = abaye ∧ gap < 3*u) ∨ (p = rava ∧ (gap < 3*u ∨ u ≤ width))

theorem window (u g w : Nat) :
    (linked rava u g w ∧ ¬ linked abaye u g w) ↔ 3*u ≤ g ∧ u ≤ w := by
  have ne : rava ≠ abaye := by decide
  simp [linked,ne,Ne.symm ne]
  <;> omega

theorem boundary (u : Nat) (pos : 0 < u) :
    linked abaye u (3*u-1) 0 ∧ ¬ linked abaye u (3*u) u ∧
    ¬ linked rava u (3*u) (u-1) ∧ linked rava u (3*u) u := by
  have ne : rava ≠ abaye := by decide
  simp [linked,ne,Ne.symm ne]
  <;> omega

theorem inferWidth (u w : Nat) :
    (∀ g, linked rava u g w) ↔ u ≤ w := by
  constructor
  · intro h
    rcases h (3*u) with ⟨n,_⟩|⟨_,a⟩
    · exact False.elim ((by decide : rava ≠ abaye) n)
    · exact a.resolve_left (Nat.lt_irrefl _)
  · exact fun h _ => Or.inr ⟨rfl,Or.inr h⟩

end Talmud.LayeredRoof
