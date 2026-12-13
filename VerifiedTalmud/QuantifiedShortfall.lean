import VerifiedTalmud.Catalog
/-! 69a:8. ARGUMENT Rava’s exception for quantity errors is independent of the ordinary threshold. Use abstract integral quantities. -/
namespace Talmud.QuantifiedShortfall
open Catalog

def reopen (p : Person) (promised delivered threshold : Nat) :=
  delivered < promised ∧ (p = «rava» ∨ threshold ≤ promised - delivered)

theorem below (t : Nat) (h : 1 < t) : reopen «rava» 6 5 t ∧ ¬ t ≤ 6-5 := by
  simp [reopen]; omega

theorem independent (p d t u : Nat) : reopen «rava» p d t ↔ reopen «rava» p d u := by
  simp [reopen]

end Talmud.QuantifiedShortfall
