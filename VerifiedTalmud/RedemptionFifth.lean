import VerifiedTalmud.Catalog
/-! 53b:11–54a:2. In Ravina’s examples the extra payment is based on the original bid. Work in whole units. -/
namespace Talmud.RedemptionFifth
open Catalog

def fits (p : Person) (base bid total : Nat) :=
  p = «ravina-(i)» ∧ ∃ fee, 5 * fee = base + fee ∧ total = bid + fee
theorem recover (b x y : Nat) : fits «ravina-(i)» b x y ↔ 4*y = 4*x+b := by
  constructor
  · rintro ⟨_,f,h,g⟩; omega
  · intro h; exact ⟨rfl,y-x,by omega,by omega⟩
theorem series (x y : Nat) : fits «ravina-(i)» 20 x y ↔ y = x+5 := by rw [recover]; omega
theorem examples : [21,22,23,24,25].map (fun n => n+5) = [26,27,28,29,30] ∧
    fits «ravina-(i)» 20 25 30 ∧ ¬ fits «ravina-(i)» 20 25 29 := by
  rw [series,series]; decide
theorem strict (b x y : Nat) (p : 0 < b) (h : fits «ravina-(i)» b x y) :
    5*(y-x) ≠ b := by rw [recover] at h; omega

end Talmud.RedemptionFifth
