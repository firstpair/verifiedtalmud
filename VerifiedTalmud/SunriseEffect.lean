import VerifiedTalmud.Catalog

namespace Talmud.SunriseEffect
open Catalog

/- SOURCE: Avodah Zarah 37a:10.
MODELING: Abaye’s effective date for the future sunrise formula. Exclude equality when comparing death and effect. -/

def posthumous (p : Person) (death : Nat) (sunrise : Nat) := p=abaye ∧ death<sunrise

def early (death : Nat) (writing : Nat) := writing<death

theorem interveningDeath (death : Nat) (sunrise : Nat) (writing : Nat) : early death writing ∧ posthumous abaye death sunrise ↔ writing<death ∧ death<sunrise := by
  unfold posthumous early at *
  grind

theorem noChangeByEarlierWriting (death : Nat) (sunrise : Nat) (writing : Nat) (prior : Nat) : early death writing → posthumous abaye death sunrise → prior≤writing → early death prior ∧ posthumous abaye death sunrise := by
  unfold posthumous early at *
  grind

end Talmud.SunriseEffect
