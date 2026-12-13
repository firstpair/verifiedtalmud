import VerifiedTalmud.Catalog

namespace Talmud.SimlaiTally
open Catalog

/- SOURCE: Avodah Zarah 37a:3–4.
MODELING: Simlai counts oil and proposed bread against the three decisions of Yose ben Yoezer. Account separately for the additional prior permission reported in reply. -/

def tally (p : Person) (initial : Nat) (overlooked : Nat) (afterCount : Nat) := p=«rabbi-simlai» ∧ initial=1 ∧ afterCount=initial+overlooked+1

def precedent (p : Person) (afterCount : Nat) := p=«yose-b-yoezer» ∧ afterCount=3

theorem missingRuling (initial : Nat) (overlooked : Nat) (afterCount : Nat) : tally «rabbi-simlai» initial overlooked afterCount → (precedent «yose-b-yoezer» afterCount ↔ overlooked=1) := by
  unfold tally precedent at *
  grind

theorem originalCount (initial : Nat) (overlooked : Nat) (afterCount : Nat) : tally «rabbi-simlai» initial overlooked afterCount → overlooked=0 → afterCount+1=3 ∧ ¬precedent «yose-b-yoezer» afterCount := by
  unfold tally precedent at *
  grind

end Talmud.SimlaiTally
