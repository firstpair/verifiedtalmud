import VerifiedTalmud.Catalog
/-! 63b:15. PAYMENTS Compare principal-inclusive amounts as multiples of a common positive valuation. -/
namespace Talmud.DepositMultipliers
open Catalog

def fees (reporter teacher : Person) (v basic sheep cattle : Nat) :=
  reporter = «rabbi-chiyya-b-abba» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ basic = 2*v ∧ sheep = 4*v ∧ cattle = 5*v

theorem excess (v d s c : Nat) (h : fees «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» v d s c) :
    s - d = d ∧ c-s = v ∧ 2*(c-s) = d := by unfold fees at h; omega

theorem reconstruct (d s c : Nat) :
    (∃ v, fees «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» v d s c) ↔ s = 2*d ∧ 2*c = 5*d := by
  constructor
  · rintro ⟨v,h⟩; unfold fees at h; omega
  · intro h; exact ⟨d/2,rfl,rfl,by omega,by omega,by omega⟩

end Talmud.DepositMultipliers
