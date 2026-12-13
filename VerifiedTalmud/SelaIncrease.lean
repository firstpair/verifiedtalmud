import VerifiedTalmud.Catalog

namespace Talmud.SelaIncrease
open Catalog

/- SOURCE: Bekhorot 50a:3–6.
MODELING: Count in ma’ot. Rava starts from twenty per biblical sela and six per dinar. The exchange-premium calculation uses the later 48-pundeyon standard separately. -/

def conversion (speaker : Person) (s d rem : Nat) :=
  speaker = «rava» ∧ 20*s = 6*d+rem ∧ rem < 6

theorem integral (s : Nat) :
    (∃ d, conversion «rava» s d 0) ↔ s % 3 = 0 := by
  constructor
  · rintro ⟨d,_,h⟩
    omega
  · intro h
    exact ⟨10*(s/3),rfl,by omega⟩

theorem unique (s d rem : Nat) :
    conversion «rava» s d rem ↔ d = 3*s+s/3 ∧ rem = 2*(s%3) := by
  simp only [conversion,true_and]
  omega

theorem sixth (s d rem : Nat) (h : conversion «rava» s d rem) :
    6*(24*s - (6*d+rem)) = 24*s ∧ 5*(24*s - (6*d+rem)) = 6*d+rem := by
  unfold conversion at h
  omega

theorem premium (lots : Nat) : 49*49*lots = 50*48*lots + lots := by omega

end Talmud.SelaIncrease
