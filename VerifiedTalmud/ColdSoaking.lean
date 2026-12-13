import VerifiedTalmud.Catalog

namespace Talmud.ColdSoaking
open Catalog

/- SOURCE: Shabbat 140a:15–16.
MODELING: Yannai’s rejection and Yose’s individual permission. Variables denote permission at each temperature. -/

def majority (p : Person) (cold : Prop) (hot : Prop) := p=«rabbi-yannai» ∧ ¬cold ∧ ¬hot

def minority (p : Person) (cold : Prop) (hot : Prop) := p=«rabbi-yose-b-chalafta» ∧ cold ∧ ¬hot

theorem commonExclusion (cold : Prop) (hot : Prop) : majority «rabbi-yannai» cold hot ∨ minority «rabbi-yose-b-chalafta» cold hot ↔ ¬hot := by
  unfold majority minority at *
  grind

theorem coldQuestion (cold : Prop) (hot : Prop) : ¬hot → (¬majority «rabbi-yannai» cold hot ↔ minority «rabbi-yose-b-chalafta» cold hot) := by
  unfold majority minority at *
  grind

end Talmud.ColdSoaking
