import VerifiedTalmud.Catalog

namespace Talmud.StrawForCamel
open Catalog

/- SOURCE: Shabbat 76a:2–3.
MODELING: Compare the reasons of Rav Yosef and Abaye for a cow-sized portion intended for a camel. Use arbitrary positive mouthful requirements with suitability modeled by reaching the relevant count. -/

def intended (p : Person) (amount : Nat) (camel : Nat) := p=«rav-yosef-b-chiyya» ∧ camel≤amount

def available (p : Person) (amount : Nat) (cow : Nat) := p=abaye ∧ cow≤amount

theorem disputedBand (amount : Nat) (cow : Nat) (camel : Nat) : available abaye amount cow ∧ ¬intended «rav-yosef-b-chiyya» amount camel ↔ cow≤amount ∧ amount<camel := by
  unfold intended available at *
  grind

theorem firstDisagreement (cow : Nat) (camel : Nat) : ¬(intended «rav-yosef-b-chiyya» cow camel ↔ available abaye cow cow) ↔ cow<camel := by
  unfold intended available at *
  grind

end Talmud.StrawForCamel
