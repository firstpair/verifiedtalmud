import VerifiedTalmud.Catalog

namespace Talmud.SistersRemainder
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:6:4.
MODELING: Compare Hanina's second allotment then equal split with the plain division on Yohanan's no-collection position. Use exact shares and treat the computed tenth as given. -/

def priority (balance : Nat) (tenth : Nat) (share : Nat) := balance=tenth+2*share

def plain (p : Person) (balance : Nat) (equal : Nat) := p=«rabbi-yochanan-b-napacha» ∧ balance=2*equal

theorem effectOnFirstSister (balance : Nat) (tenth : Nat) (share : Nat) (equal : Nat) : priority balance tenth share → plain «rabbi-yochanan-b-napacha» balance equal → 2*(equal-share)=tenth := by
  unfold priority plain at *
  grind

theorem effectOnSecondSister (balance : Nat) (tenth : Nat) (share : Nat) (equal : Nat) : priority balance tenth share → plain «rabbi-yochanan-b-napacha» balance equal → 0<tenth → equal<tenth+share ∧ tenth+share-equal=equal-share := by
  unfold priority plain at *
  grind

end Talmud.SistersRemainder
