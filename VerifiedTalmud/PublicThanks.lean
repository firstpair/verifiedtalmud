import VerifiedTalmud.Catalog

namespace Talmud.PublicThanks
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:3:3.
MODELING: Apply the public qualification following Samuel bar Isaac’s citation to the repeated formula. Private supplication is classified separately. -/

def silence (p : Person) (repeated : Prop) (publicPrayer : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ repeated ∧ publicPrayer

def supplication (repeated : Prop) (publicPrayer : Prop) := repeated ∧ ¬publicPrayer

theorem exhaustiveContexts (repeated : Prop) (publicPrayer : Prop) : repeated → (silence «rabbi-shmuel-b-yitzhak» repeated publicPrayer ↔ ¬supplication repeated publicPrayer) := by
  unfold silence supplication at *
  grind

theorem changeOfSetting (repeated : Prop) (publicPrayer : Prop) : silence «rabbi-shmuel-b-yitzhak» repeated (¬publicPrayer) ↔ supplication repeated publicPrayer := by
  unfold silence supplication at *
  grind

end Talmud.PublicThanks
