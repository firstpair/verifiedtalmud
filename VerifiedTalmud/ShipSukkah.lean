import VerifiedTalmud.Catalog

namespace Talmud.ShipSukkah
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:4:3.
MODELING: Akiva’s shipboard shelter was blown off. Model failure when wind exceeds resistance. Test whether the observation alone implies failure under an ordinary wind without supplying its magnitude. -/

def lost (p : Person) (wind : Nat) (resistance : Nat) := p=Person.akiva ∧ resistance<wind

theorem boundNeeded (wind : Nat) (resistance : Nat) (ordinary : Nat) : lost Person.akiva wind resistance → wind≤ordinary → lost Person.akiva ordinary resistance := by
  unfold lost at *
  grind

theorem strongerGust (wind : Nat) (ordinary : Nat) : ordinary<wind → lost Person.akiva wind ordinary ∧ ¬lost Person.akiva ordinary ordinary := by
  unfold lost at *
  grind

end Talmud.ShipSukkah
