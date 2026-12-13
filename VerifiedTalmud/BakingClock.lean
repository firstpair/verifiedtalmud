import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:11:4. The discussion of mixtures invokes successive bakings after
Passover. Preserve the unstable locality in the rushed baker's case.
MODEL: count successive loads and distinct baking days. Restrict the
compressed schedule to the circumstances specified, not all households.
-/

namespace Talmud.BakingClock
open Catalog

def household (speaker : Person) (special : Prop) (weeks loads : Nat) :=
  speaker = «rabbi-shimon-b-elazar» ∧
    (3 ≤ weeks ∨ (special ∧ weeks = 1 ∧ 3 ≤ loads))

def rural (speaker : Person) (days loads : Nat) :=
  speaker = «shimon-bar-yochai» ∧ 3 ≤ days ∧ 3 ≤ loads

theorem earlyHousehold (special : Prop) (w n : Nat) :
    (household «rabbi-shimon-b-elazar» special w n ∧ w < 3) ↔
      special ∧ w = 1 ∧ 3 ≤ n := by
  simp [household]
  grind

theorem dailyReserve (days loads : Nat) (bakes : days ≤ loads) :
    (3 ≤ loads ∧ ¬rural «shimon-bar-yochai» days loads) ↔
      days < 3 ∧ 3-days ≤ loads-days := by
  simp [rural]
  omega

theorem loadsInsufficient (n : Nat) (h : 3 ≤ n) :
    ∃ a b, 0 < a ∧ a ≤ n ∧ b ≤ n ∧
      ¬rural «shimon-bar-yochai» a n ∧ rural «shimon-bar-yochai» b n := by
  exact ⟨1,3,by decide,by omega,h,by simp [rural],rfl,by decide,h⟩

def transmission (speaker : Person) (authorship practice : Prop) :=
  (speaker = «rebbi-hanina-eyntanaya» ∧ authorship) ∨
  (speaker = «rabbi-ila-jerusalem» ∧ practice)

theorem scopeDifference :
    ¬∀ a p, transmission «rabbi-ila-jerusalem» a p →
      transmission «rebbi-hanina-eyntanaya» a p := by
  intro h
  have v := h False True (Or.inr ⟨rfl,trivial⟩)
  simp [transmission, «rebbi-hanina-eyntanaya», «rabbi-ila-jerusalem»] at v

end Talmud.BakingClock
