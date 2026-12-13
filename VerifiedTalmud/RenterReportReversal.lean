import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 45b:2-4. The first attribution gives Rabbi Yehuda the paid-bailee standard while Abaye invokes a reversed report giving it to Rabbi Meir.
MODEL: Model the two transmissions of the renter’s rule. Take the two standards as exhaustive. Compare loss cases where a paid custodian would owe p and an unpaid one u.
-/
namespace Talmud.RenterReportReversal
open Catalog

def test (v : Person) (r p u : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ ((¬r ∧ p) ∨ (r ∧ u))) ∨ (v=«rabbi-meir» ∧ ((r ∧ p) ∨ (¬r ∧ u)))

theorem criterion (r p u : Prop) :
    (test «rabbi-yehudah-b-ilai» r p u ↔ test «rabbi-meir» (¬r) p u) ∧ ((test «rabbi-yehudah-b-ilai» r p u ↔ test «rabbi-meir» r p u) ↔ (p ↔ u)) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (p u : Prop) :
    test «rabbi-yehudah-b-ilai» False p u ∧ ¬test «rabbi-meir» False p u ∧ test «rabbi-meir» True p u ↔ p ∧ ¬u := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.RenterReportReversal
