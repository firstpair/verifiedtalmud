import VerifiedTalmud.Catalog

namespace Talmud.SurplusAfterDeath
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:4:2.
MODELING: Compare the consecration verdicts on Yohanan's reconstruction, limiting his disputed surplus to the case after death. Keep the separate interpretation of Lakish apart. -/

def meir (p : Person) (sacred : Prop) := p=«rabbi-meir» ∧ sacred

def sandalMaker (p : Person) (maintenance : Prop) (sacred : Prop) := p=«rabbi-yohanan-hasandlar» ∧ (sacred ↔ maintenance)

theorem narrowDispute (maintenance : Prop) (posthumous : Prop) (sacred : Prop) : posthumous → (¬(meir «rabbi-meir» sacred ↔ sandalMaker «rabbi-yohanan-hasandlar» maintenance sacred) ↔ ¬maintenance) := by
  unfold meir sandalMaker at *
  grind

theorem consensusIdentifiesProvision (maintenance : Prop) (sacred : Prop) : meir «rabbi-meir» sacred ∧ sandalMaker «rabbi-yohanan-hasandlar» maintenance sacred ↔ sacred ∧ maintenance := by
  unfold meir sandalMaker at *
  grind

end Talmud.SurplusAfterDeath
