import VerifiedTalmud.Catalog

namespace Talmud.MondayReference
open Catalog

/- SOURCE: Pesachim 58b:8.
MODELING: Rava shifts the comparison from a Passover eve occurring on Monday to an ordinary Monday. Keep both times symbolic, without inferring a particular hour from this fragment. -/

def ordinary (p : Person) (ordinaryMonday : Nat) (observed : Nat) := p=rava ∧ observed=ordinaryMonday

def eve (eveMonday : Nat) (observed : Nat) := observed=eveMonday

theorem effectOfRephrasing (ordinaryMonday : Nat) (eveMonday : Nat) (observed : Nat) : ordinaryMonday≠eveMonday → ordinary rava ordinaryMonday observed → ¬eve eveMonday observed := by
  unfold ordinary eve at *
  grind

theorem observableDelay (ordinaryMonday : Nat) (eveMonday : Nat) (observed : Nat) : eveMonday<ordinaryMonday → ordinary rava ordinaryMonday observed → 0<observed-eveMonday ∧ observed-eveMonday=ordinaryMonday-eveMonday := by
  unfold ordinary at *
  grind

end Talmud.MondayReference
