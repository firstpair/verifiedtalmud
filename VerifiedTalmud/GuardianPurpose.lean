import VerifiedTalmud.Catalog

namespace Talmud.GuardianPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:4:4.
MODELING: Yohanan distinguishes initial beneficial purpose from later loss. Compare Yose bar Hanina’s refusal subject to the ox exception. -/

def initial (p : Person) (beneficial : Prop) := p=«rabbi-yochanan-b-napacha» ∧ beneficial

def exceptional (p : Person) (ox : Prop) := p=«rabbi-yose-b-chanina» ∧ ox

theorem laterLoss (beneficial : Prop) (loss : Prop) (ox : Prop) : ¬ox → loss → (initial «rabbi-yochanan-b-napacha» beneficial ∧ ¬exceptional «rabbi-yose-b-chanina» ox ↔ beneficial) := by
  unfold initial exceptional at *
  grind

theorem separateRationale  : exceptional «rabbi-yose-b-chanina» True ∧ ¬initial «rabbi-yochanan-b-napacha» False := by
  unfold initial exceptional at *
  grind

end Talmud.GuardianPurpose
