import VerifiedTalmud.Catalog

namespace Talmud.BurialLocationChoice
open Catalog

/- SOURCE: Sotah 45b:13–14.
MODELING: Each opinion treats one discovery site as the original location of an unattended deceased person. Both follow the premise of burial there. These identifiers carry no distance information. Keep this issue separate from the following question of measurement. -/

def eliezer (p : Person) (bodySite : Nat) (origin : Nat) := p=Person.eliezer ∧ origin=bodySite

def akiva (p : Person) (headSite : Nat) (origin : Nat) := p=Person.akiva ∧ origin=headSite

def locationRight (burial : Nat) (origin : Nat) := burial=origin

theorem sourceOfDisagreement (headSite : Nat) (bodySite : Nat) (burial : Nat) (origin : Nat) : locationRight burial origin → eliezer Person.eliezer bodySite origin ∨ akiva Person.akiva headSite origin → (burial=headSite ∧ burial=bodySite ↔ headSite=bodySite) := by
  unfold eliezer akiva locationRight at *
  grind

theorem decidingBetweenReconstructions (headSite : Nat) (bodySite : Nat) (burial : Nat) (origin : Nat) : locationRight burial origin → headSite≠bodySite → (akiva Person.akiva headSite origin ↔ burial=headSite ∧ ¬eliezer Person.eliezer bodySite origin) := by
  unfold eliezer akiva locationRight at *
  grind

end Talmud.BurialLocationChoice
