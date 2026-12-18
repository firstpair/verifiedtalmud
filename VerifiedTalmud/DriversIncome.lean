import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DriversIncome
open Catalog

/- SOURCE: Ketubot 62b:2.
MODELING: An additive illustration of Abaye’s comparison. One kav plus a companionship premium is strictly preferred to ten kav. No universal utility claim. -/

def preference (p : Person) (unit : Nat) (bonus : Nat) := p=abaye ∧ unit+bonus>10*unit

def attribution2 : List String := ["א\"ל", "רבה", "בר", "רב", "חנן", "לאביי", "חמר", "ונעשה", "גמל", "מאי", "א\"ל", "רוצה", "אשה", "בקב", "ותיפלות", "מעשרה", "קבין", "ופרישות:"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((attribution2.drop 1).take 4 = ["רבה", "בר", "רב", "חנן"]) else
  false

theorem premiumBound (unit : Nat) (bonus : Nat) : (participant «rabbah-b-rav-chanan» = true) ∧
    (preference abaye unit bonus ↔ 9*unit<bonus) := by
  refine ⟨by decide, ?_⟩
  unfold preference at *
  grind

theorem indifferenceBoundary (unit : Nat) (bonus : Nat) : (participant «rabbah-b-rav-chanan» = true) ∧
    (preference abaye unit bonus → (¬preference abaye unit (bonus-1) ↔ bonus=9*unit+1)) := by
  refine ⟨by decide, ?_⟩
  unfold preference at *
  grind

end Talmud.DriversIncome
