import VerifiedTalmud.Catalog

namespace Talmud.BedDirections
open Catalog

/- SOURCE: Shabbat 85b:4–5.
MODELING: Model Rav Ashi’s proposed demarcation using two possible sowing directions. Test its geometry only. Ravina’s objection is not decided. -/

def distinctRows (p : Person) (a b : Bool) := p=«rav-ashi» ∧ a≠b

theorem forced (a x y : Bool) (h : distinctRows «rav-ashi» a x) (k : distinctRows «rav-ashi» a y) : x=y := by
  unfold distinctRows at *
  cases a <;> cases x <;> cases y <;> simp_all

theorem triangle (a b c : Bool) (h : distinctRows «rav-ashi» a b) (k : distinctRows «rav-ashi» b c) : ¬distinctRows «rav-ashi» c a := by
  unfold distinctRows at *
  cases a <;> cases b <;> cases c <;> simp_all

end Talmud.BedDirections
