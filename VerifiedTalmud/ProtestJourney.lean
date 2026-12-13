import VerifiedTalmud.Catalog

namespace Talmud.ProtestJourney
open Catalog

/- SOURCE: Bava Batra 39a:5–6.
MODELING: Judah’s three-year example allocates one year each to possession, notification and return. Compare Nahman’s remote protest with returning as practical advice, with no extra delay. -/

def ready (p : Person) (trip budget : Nat) :=
 (p=«rav-nachman-b-yaakov» ∧ 2≤budget) ∨ (p=«rabbi-yehudah-b-ilai» ∧ 2+trip≤budget)

theorem gap (r b : Nat) : ready «rav-nachman-b-yaakov» r b ∧ ¬ready «rabbi-yehudah-b-ilai» r b ↔ 2≤b ∧ b-2<r := by
  have ne : «rav-nachman-b-yaakov» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold ready; grind

theorem year (r : Nat) : ready «rabbi-yehudah-b-ilai» r 3 ↔ r≤1 := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rav-nachman-b-yaakov» := by decide
  unfold ready; grind

end Talmud.ProtestJourney
