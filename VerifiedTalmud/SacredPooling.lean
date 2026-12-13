import VerifiedTalmud.Catalog

namespace Talmud.SacredPooling
open Catalog
set_option autoImplicit false

/-! SOURCE mixed aggregation for misuse. Separate the scope of
the verse in the school's final formulation from the scope of law. -/
def pooled (altar upkeep unit : Nat) := unit ≤ altar + upkeep
def fromVerse (school : Person) (upkeep unit : Nat) :=
  school = «rabbi-yannai» ∧ unit ≤ upkeep

theorem mixed_only (a b u : Nat) :
    (pooled a b u ∧ a < u ∧ b < u) ↔ a < u ∧ u-a ≤ b ∧ b < u := by
  unfold pooled
  omega

theorem verse_gap (a b u : Nat) :
    (pooled a b u ∧ ¬fromVerse «rabbi-yannai» b u) ↔ b < u ∧ u-b ≤ a := by
  simp [pooled,fromVerse]
  omega

theorem positive_split (u : Nat) :
    (∃ a b, a < u ∧ ¬fromVerse «rabbi-yannai» b u ∧ pooled a b u) ↔ 1 < u := by
  simp only [pooled,fromVerse,true_and]
  constructor
  · rintro ⟨a,b,k⟩
    omega
  · intro h
    exact ⟨1,u-1,by omega⟩

end Talmud.SacredPooling
