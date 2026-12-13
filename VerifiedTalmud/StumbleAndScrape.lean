import VerifiedTalmud.Catalog

namespace Talmud.StumbleAndScrape
open Catalog

/- SOURCE: Bava Kamma 28b:13–14.
MODELING: Hold fixed a scrape on the stone. Compare Eleazar's test with the objection invoking Natan where another source of loss cannot pay. Only full recovery against the stone owner is tracked. -/

def eleazar (p : Person) (stoneStart : Prop) (stoneFinish : Prop) := p=«rabbi-elazar-b-pedat» ∧ stoneStart ∧ stoneFinish

def objection (p : Person) (stoneStart : Prop) (stoneFinish : Prop) (otherPays : Prop) := p=«rabbi-natan-habavli» ∧ stoneFinish ∧ (stoneStart ∨ ¬otherPays)

theorem additionalFullRecovery (stoneStart : Prop) (stoneFinish : Prop) (otherPays : Prop) : objection «rabbi-natan-habavli» stoneStart stoneFinish otherPays ∧ ¬eleazar «rabbi-elazar-b-pedat» stoneStart stoneFinish ↔ stoneFinish ∧ ¬stoneStart ∧ ¬otherPays := by
  unfold eleazar objection at *
  grind

theorem identifyingTheInitialCause (stoneStart : Prop) (stoneFinish : Prop) (otherPays : Prop) : stoneFinish → otherPays → ((objection «rabbi-natan-habavli» stoneStart stoneFinish otherPays ↔ eleazar «rabbi-elazar-b-pedat» stoneStart stoneFinish) ∧ (objection «rabbi-natan-habavli» stoneStart stoneFinish otherPays ↔ stoneStart)) := by
  unfold eleazar objection at *
  grind

end Talmud.StumbleAndScrape
