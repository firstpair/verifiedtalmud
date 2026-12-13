import VerifiedTalmud.Catalog

namespace Talmud.CopperTrades
open Catalog

/- SOURCE: Ketubot 77a:13.
MODELING: Compare Rav Ashi's vessel worker with Rabbah bar bar Hana's worker cutting copper at source and the baraita's supporting description. Roles may overlap. -/

def smith (p : Person) (vessels : Prop) := p=«rav-ashi» ∧ vessels

def cutter (p : Person) (rawCut : Prop) := p=«rabbah-bar-bar-chanah» ∧ rawCut

theorem decisiveOccupation (vessels : Prop) (rawCut : Prop) : ¬(smith «rav-ashi» vessels ↔ cutter «rabbah-bar-bar-chanah» rawCut) ↔ (vessels ↔ ¬rawCut) := by
  unfold smith cutter at *
  grind

theorem baraitaWitness (vessels : Prop) (rawCut : Prop) : rawCut → cutter «rabbah-bar-bar-chanah» rawCut ∧ (¬smith «rav-ashi» vessels ↔ ¬vessels) := by
  unfold smith cutter at *
  grind

end Talmud.CopperTrades
