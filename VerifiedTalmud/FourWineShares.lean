import VerifiedTalmud.Catalog

namespace Talmud.FourWineShares
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 3:2:3.
MODELING: Zeira asks about the cup. Under Hiyya’s aggregate reading divide the stated Italic measure equally among four cups before dilution, without converting modern units. -/

def equalWine (p : Person) (quarter : Nat) (cup : Nat) := p=«rabbi-chiyya» ∧ quarter=4*cup

theorem halfMeasure (quarter : Nat) (cup : Nat) : equalWine «rabbi-chiyya» quarter cup → 2*cup+2*cup=quarter := by
  unfold equalWine at *
  grind

theorem dilutionEffect (quarter : Nat) (cup : Nat) (extra : Nat) : equalWine «rabbi-chiyya» quarter cup → 4*(cup+extra)=quarter+4*extra := by
  unfold equalWine at *
  grind

end Talmud.FourWineShares
