import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin  9:2:2. Ahiyya distinguishes the current Sabbath from the next.
MODEL: accept the separate-eruv resolution and continuity on the Sabbath
of the breach, as proposed in note 43. No reconstruction of the reversed
geometric descriptions highlighted by note 45.
-/
namespace Talmud.CourtBreach
open Catalog

inductive Arrangement where
  | together | separate | absent
  deriving DecidableEq
open Arrangement

def allowed (source : Person) (a : Arrangement) (large : Prop) (elapsed : Nat) :=
  source = «rebbi-ahiyya» ∧
    (a = together ∨ (a = separate ∧ (large ∨ elapsed = 0)))

theorem lostPermission (a : Arrangement) (large : Prop) :
    (allowed «rebbi-ahiyya» a large 0 ∧ ¬ allowed «rebbi-ahiyya» a large 1) ↔
      a = separate ∧ ¬large := by
  cases a <;> simp [allowed]

theorem reconstruct (a b : Arrangement) :
    (∀ w, allowed «rebbi-ahiyya» a False w ↔ allowed «rebbi-ahiyya» b False w) ↔
      a = b := by
  constructor
  · intro h
    have first := h 0
    have later := h 1
    clear h
    cases a <;> cases b <;> simp_all [allowed]
  · rintro rfl _
    exact Iff.rfl

theorem largerInsufficient :
    ∃ a b, a ≠ b ∧ ∀ w, allowed «rebbi-ahiyya» a True w ↔ allowed «rebbi-ahiyya» b True w := by
  exact ⟨together,separate,by simp [allowed]⟩

end Talmud.CourtBreach
