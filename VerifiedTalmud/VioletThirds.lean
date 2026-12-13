import VerifiedTalmud.Catalog

namespace Talmud.VioletThirds
open Catalog

/- SOURCE: Shabbat 50b:6.
MODELING: Compare Rav Yosef’s description in equal thirds with Rav Nehemya bar Yosef’s no-majority test. Use positive integer quantities of the three listed ingredients. -/

def formula (p : Person) (a m v : Nat) := p=«rav-yosef-b-chiyya» ∧ 0<a ∧ a=m ∧ m=v

theorem minority (a m v : Nat) (h : formula «rav-yosef-b-chiyya» a m v) : 2*a<a+m+v := by
  unfold formula at *
  grind

theorem boundary (n : Nat) (h : 0<n) : 2*n≤n+n ∧ ¬formula «rav-yosef-b-chiyya» (2*n) n n := by
  unfold formula at *
  grind

end Talmud.VioletThirds
