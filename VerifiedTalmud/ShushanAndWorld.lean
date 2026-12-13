import VerifiedTalmud.Catalog

namespace Talmud.ShushanAndWorld
open Catalog

/- SOURCE: Megillah 7a:2.
MODELING: Use Shmuel bar Yehuda's successive local and universal enactments as a reading of second without treating either event as a month designation. -/

def stages (p : Person) (first : Nat) (second : Nat) := p=«rav-shmuel-b-yehudah» ∧ first<second

def inTown (first : Nat) (now : Nat) := first≤now

def elsewhere (second : Nat) (now : Nat) := second≤now

theorem localInterval (first : Nat) (second : Nat) (now : Nat) : stages «rav-shmuel-b-yehudah» first second → inTown first first ∧ ¬elsewhere second first ∧ (inTown first now ∧ ¬elsewhere second now ↔ first≤now ∧ now<second) := by
  unfold stages inTown elsewhere at *
  grind

theorem universalPhase (first : Nat) (second : Nat) (now : Nat) : stages «rav-shmuel-b-yehudah» first second → elsewhere second now → inTown first now ∧ now-first=now-second+(second-first) := by
  unfold stages inTown elsewhere at *
  grind

end Talmud.ShushanAndWorld
