import VerifiedTalmud.Catalog
/-! 8b:4–5. Count repetitions of each communal portion. This is an aggregate accounting test for a fixed schedule. Total counts alone do not entail matching the communal schedule. -/
namespace Talmud.SharingTheWeek
open Catalog

def quota (p : Person) (portions readings translations : Nat) :=
  p = «rabbi-yehoshua-b-levi» ∧ readings = 2*portions ∧ translations = portions
theorem compose (a b x y z w : Nat) (u : quota «rabbi-yehoshua-b-levi» a x y) (v : quota «rabbi-yehoshua-b-levi» b z w) :
    quota «rabbi-yehoshua-b-levi» (a+b) (x+z) (y+w) := by
  simp [quota] at *; omega
theorem cancel (a b x y z w : Nat) (u : quota «rabbi-yehoshua-b-levi» a x y)
    (v : quota «rabbi-yehoshua-b-levi» (a+b) (x+z) (y+w)) : quota «rabbi-yehoshua-b-levi» b z w := by
  simp [quota] at *; omega
theorem totalsInsufficient :
    quota «rabbi-yehoshua-b-levi» (1+1) (0+4) (0+2) ∧ ¬quota «rabbi-yehoshua-b-levi» 1 0 0 := by unfold quota; decide

end Talmud.SharingTheWeek
