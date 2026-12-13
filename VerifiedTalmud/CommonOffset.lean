import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:2:7. Yose places the proposed durations after a common preliminary interval. Use Joshua, Ben Azzai and Eleazar ben Phineas as named standards.
MODEL: Assign symbolic natural durations. No relative speed assumed.
-/
namespace Talmud.CommonOffset
open Catalog

def delay (v : Person) (mix drink knot : Nat) :=
  if v = «rabbi-yehoshua-b-hananyah» then mix
  else if v = «shimon-b-azzai» then drink else knot

def enough (v : Person) (a b c pre elapsed : Nat) :=
  pre + delay v a b c ≤ elapsed

theorem allThree (a b c p t : Nat) :
    (enough «rabbi-yehoshua-b-hananyah» a b c p t ∧ enough «shimon-b-azzai» a b c p t ∧
    enough «rebbi-eleazar-b-phineas» a b c p t) ↔ p + max a (max b c) ≤ t := by
  simp [enough,delay, «rabbi-yehoshua-b-hananyah», «shimon-b-azzai», «rebbi-eleazar-b-phineas»]
  omega

theorem same (a b c p : Nat) :
    (∀ t, enough «shimon-b-azzai» a b c p t ↔ enough «rebbi-eleazar-b-phineas» a b c p t) ↔ b=c := by
  simp [enough,delay, «rabbi-yehoshua-b-hananyah», «shimon-b-azzai», «rebbi-eleazar-b-phineas»]
  constructor
  · intro h
    have u := h (p+b)
    have v := h (p+c)
    omega
  · intro h; simp [h]

end Talmud.CommonOffset
