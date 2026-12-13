import VerifiedTalmud.Catalog
/-! Tamid 32b:1–4. SOURCE: the second version contrasts failure of
Alexander's riches to balance the eye with balance after covering it.
MODEL: idealize the two trials using a fixed comparison load. This tests
whether one unchanging numerical weight could explain the reversal. -/
namespace Talmud.AlexanderScale
open Catalog

def trial (p : Person) (load exposed covered : Nat) :=
  p = «alexander» ∧ load < exposed ∧ covered = load

theorem strict (l a b : Nat) (h : trial «alexander» l a b) : b < a := by
  rw [h.2.2]
  exact h.2.1

theorem noFixed (l w : Nat) : ¬trial «alexander» l w w :=
  fun h => Nat.lt_irrefl w (strict _ _ _ h)

theorem least (l a b : Nat) (h : trial «alexander» l a b) : 1 ≤ a - b := by
  have k := strict _ _ _ h
  omega

theorem arbitraryGap (l d : Nat) (h : d > 0) :
    ∃ a b, trial «alexander» l a b ∧ a - b = d :=
  ⟨l+d,l,⟨rfl,by omega,rfl⟩,by omega⟩

theorem incomparable (l a b : Nat) (h : trial «alexander» l a b) :
    ¬∀ w, trial «alexander» w a b := by
  intro all
  have e := (all a).2.2
  have k := strict _ _ _ h
  omega

end Talmud.AlexanderScale
