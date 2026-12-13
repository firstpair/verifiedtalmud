import VerifiedTalmud.Catalog

namespace Talmud.RiverStations
open Catalog
set_option autoImplicit false

def stations (p : Person) (a b c n : Nat) := p=«rav-yosef-b-chiyya» ∧ (a=n+1000 ∧ b=a+1000 ∧ c=b+1000)

theorem gaps (a b c n : Nat) (h : stations «rav-yosef-b-chiyya» a b c n) : c=n+3000 ∧ a+c=2*b := by
  unfold stations at *
  grind

theorem recover (a b c n : Nat) (h : stations «rav-yosef-b-chiyya» a b c n) : c-2000=a ∧ b-n=c-a ∧ a<b ∧ b<c := by
  unfold stations at *
  grind

end Talmud.RiverStations
