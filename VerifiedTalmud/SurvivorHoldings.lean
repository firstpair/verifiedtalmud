import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:9:1. In the mother and son case Akiva favors prior possession, while Ben Azzai objects to reopening a shared conclusion. The English repeats the spouse case in place of the Hebrew ending.
MODEL: Compare equal division with prior holdings in doubled units. No identification of actual holders.
-/
namespace Talmud.SurvivorHoldings
open Catalog

def award (v : Person) (held other : Nat) := if v=«rabbi-akiva» then 2*held else held+other

theorem silent (a b : Nat) :
    award «rabbi-akiva» a b = award «shimon-b-azzai» a b ↔ a=b := by
  simp [award,«rabbi-akiva»,«shimon-b-azzai»]; omega

theorem conservation (a b : Nat) :
    award «rabbi-akiva» a b + award «rabbi-akiva» b a =
    award «shimon-b-azzai» a b + award «shimon-b-azzai» b a := by
  simp [award,«rabbi-akiva»,«shimon-b-azzai»]; omega

end Talmud.SurvivorHoldings
