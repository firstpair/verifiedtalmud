import VerifiedTalmud.Catalog
/-! 64a:12–13. CALCULATION Use half-ma’a units. Three small coins give nine ma’ot, at a rate of one and a half per day. -/
namespace Talmud.TerapaiqinConversion
open Catalog

def total (p : Person) (coins : Nat) := if p = «rabbi-yehudah-b-ilai» then 6*coins else 0

theorem weekly (days : Nat) : 3*days = total «rabbi-yehudah-b-ilai» 3 ↔ days = 6 := by simp [total]; omega

theorem exact (coins days : Nat) : 3*days = total «rabbi-yehudah-b-ilai» coins ↔ days = 2*coins := by
  simp [total]; omega

end Talmud.TerapaiqinConversion
