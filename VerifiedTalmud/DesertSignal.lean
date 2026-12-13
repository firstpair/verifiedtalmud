import VerifiedTalmud.Catalog

namespace Talmud.DesertSignal
open Catalog
set_option autoImplicit false

/-! One walking time per mil, in arbitrary ticks. The strip and
relay observations are independent inputs. -/
inductive Sign where | relay | time | strip
def authority : Sign → Option Person
  | .relay => none
  | .time => some «rabbi-yehudah-b-ilai»
  | .strip => some «rabbi-yishmael-b-elisha»

def concludes (s : Sign) (pace elapsed : Nat) (relayed white : Prop) :=
  match s with
  | .time => 3 * pace ≤ elapsed
  | .relay => relayed
  | .strip => white

theorem wait (u w : Nat) (r b : Prop) :
    concludes .time u (u + u + w) r b ↔ u ≤ w := by
  simp [concludes]
  omega

theorem pace_limit (u v : Nat) :
    (∀ t, concludes .time u t False False → 3*v ≤ t) ↔ v ≤ u := by
  simp only [concludes]
  constructor
  · intro h
    have := h _ (Nat.le_refl _)
    omega
  · intros
    omega

theorem challenge (s : Sign) (u : Nat) (pos : 0 < u) :
    (∃ t r b, concludes s u t r b ∧ t < 3*u) ↔ authority s ≠ some «rabbi-yehudah-b-ilai» := by
  cases s
  · exact iff_of_true ⟨0,True,False,trivial,by omega⟩ (by decide)
  · simp [concludes,authority]
    <;> omega
  · exact iff_of_true ⟨0,False,True,trivial,by omega⟩ (by decide)

theorem distinguishes (s : Sign) (u : Nat) (pos : 0 < u) :
    concludes s u 0 False True ↔ authority s = some «rabbi-yishmael-b-elisha» := by
  cases s
  · exact iff_of_false id (by decide)
  · exact iff_of_false (by simp [concludes]; omega) (by decide)
  · exact iff_of_true trivial rfl

theorem consensus (u t : Nat) (r w : Prop) :
    (∀ s, concludes s u t r w) ↔ 3*u ≤ t ∧ r ∧ w := by
  constructor
  · exact fun h => ⟨h .time,h .relay,h .strip⟩
  · rintro ⟨k,i,j⟩ s
    cases s <;> assumption

end Talmud.DesertSignal
