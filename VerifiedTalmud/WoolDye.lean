import VerifiedTalmud.Catalog

/-!
# Wrong color, wrong article and short delivery

SOURCE: Jerusalem Talmud Bava Kamma 9:5:1–3 (Venice), Bava Kamma
100b:2–3 and 101a:2–3. Compare a color substitution with a chair
made instead of a bench and with a poorly made article of the right
kind. Rabbi Meir awards raw value for substitution. Rabbi Yehuda
leaves the article with its owner subject to a capped payment.

MODELING: Use nonnegative enhancements. Equal enhancement and expense
give their common value. Compare net owner value, treating the goods as
worth their appraised price. A tie in value need not give the same title.

SOURCE: Jerusalem 9:5:2. Compare chemical damage alone. Guggenheimer
reads Shmuel's "even" restrictively, so avoid extrapolating to the vat.
At 9:5:3 follow his reading of the wage reduction and Rabbi Yonah's
analogy. The alternative attribution to Rabbi Yose is not used.

MODELING: Treat lost value as deducted from agreed wages, floored
at zero. This extrapolation does not settle further claims if the gap
exceeds wages. The example about wheat needs a separate price per unit.
-/

namespace Talmud.WoolDye
open Catalog

def net (teacher : Person) (substitution : Bool) (raw gain cost value : Nat) : Prop :=
  (teacher = «rabbi-meir» ∧ substitution = true ∧ value = raw) ∨
  ((teacher = «rabbi-yehudah-b-ilai» ∨ (teacher = «rabbi-meir» ∧ substitution = false)) ∧
    value + min gain cost = raw + gain)

theorem owner_value (raw gain cost v : Nat) :
    net «rabbi-yehudah-b-ilai» true raw gain cost v ↔ v = raw + (gain - cost) := by
  simp [net, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  omega

theorem strict_gain (r g c x y : Nat)
    (a : net «rabbi-meir» true r g c x) (b : net «rabbi-yehudah-b-ilai» true r g c y) :
    x ≤ y ∧ (x < y ↔ c < g) := by
  simp [net, «rabbi-meir», «rabbi-yehudah-b-ilai»] at a b
  omega

theorem quality_exception (r g c v : Nat) :
    net «rabbi-meir» false r g c v ↔ net «rabbi-yehudah-b-ilai» true r g c v := by
  simp [net, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem quality_matters (r g c : Nat) :
    (∃ v, net «rabbi-meir» false r g c v ∧ ¬ net «rabbi-meir» true r g c v) ↔ c < g := by
  simp [net, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  constructor
  · rintro ⟨v,h,k⟩
    omega
  · intro h
    exact ⟨r + (g-c), by omega⟩

def chemical (teacher : Person) (raw remainder received : Nat) : Prop :=
  (teacher = «rav-huna» ∧ received = raw) ∨
  (teacher = «shmuel-(amora)» ∧ received = remainder)

theorem chemical_gap (r v a b : Nat) (loss : v ≤ r)
    (x : chemical «rav-huna» r v a) (y : chemical «shmuel-(amora)» r v b) :
    a = b + (r-v) ∧ (a = b ↔ r = v) := by
  simp [chemical, «rav-huna», «shmuel-(amora)»] at x y
  omega

def retainedFee (expected actual fee : Nat) := fee - (expected - actual)

theorem owner_made_whole (e a fee : Nat) (short : a ≤ e) :
    a + (fee - retainedFee e a fee) = e ↔ e - a ≤ fee := by
  unfold retainedFee
  omega

theorem dye_example (fee : Nat) :
    retainedFee 25 20 fee = 5 ↔ fee = 10 := by
  unfold retainedFee
  omega

def wheatFee (teacher : Person) (price fee paid : Nat) :=
  teacher = «rabbi-yonah» ∧ paid = fee - 5 * price

theorem same_shortfall (p f paid : Nat) (h : wheatFee «rabbi-yonah» p f paid) :
    paid = retainedFee (25*p) (20*p) f := by
  unfold wheatFee at h
  unfold retainedFee
  omega

theorem unit_matters (p f paid : Nat) (room : 5 < f)
    (h : wheatFee «rabbi-yonah» p f paid) :
    paid = retainedFee 25 20 f ↔ p = 1 := by
  unfold wheatFee at h
  unfold retainedFee
  omega

end Talmud.WoolDye
