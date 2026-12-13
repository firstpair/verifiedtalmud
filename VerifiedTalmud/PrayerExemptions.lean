import VerifiedTalmud.Catalog

namespace Talmud.PrayerExemptions
open Catalog
set_option autoImplicit false

def personal (p : Person) (spoken petitioned : Nat) (n : Nat) :=
  p = «rabbi-yehudah-b-pazi» ∧ spoken = n ∧ petitioned = n

theorem total (a b n : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    personal «rabbi-yehudah-b-pazi» a b n ↔ a+b = 2*n := by
  simp [personal]
  omega

theorem single_voice (n : Nat) :
    personal «rabbi-yehudah-b-pazi» 1 1 n ↔ n = 1 := by
  simp [personal]
  omega

/- The contrast between time of day and duration of an obligation.
   Each profile records night applicability and whether the duty ends. -/
def challenge (p : Person) (night ends : Bool) :=
  p = «rebbi-jacob-the-southerner» ∧ night = true ∧ ends = false

theorem night_alone (classify : Bool → Prop) :
    ¬∀ n e, challenge «rebbi-jacob-the-southerner» n e ↔ classify n := by
  intro h
  have a := h true false
  have b := h true true
  simp [challenge] at a b
  exact b a

theorem minimal_pair (f : Bool → Bool → Prop)
    (study : f true false) (sukkah : ¬f true true)
    (lulav : ¬f false true) (n e : Bool) (seen : n = true ∨ e = true) :
    f n e ↔ challenge «rebbi-jacob-the-southerner» n e := by
  cases n <;> cases e <;> simp [challenge,study,sukkah,lulav] at *

end Talmud.PrayerExemptions
