import VerifiedTalmud.Catalog

namespace Talmud.SevenYearException
open Catalog

/- SOURCE: Chullin 17a:12–13.
MODELING: Number conquest years from one. Contrast general permission suggested by Rav's example with the restriction to booty. No resolution assumed. -/

def broad (p : Person) (year : Nat) := p=rav ∧ 1≤year ∧ year≤7

def narrow (year : Nat) (spoil : Prop) := 1≤year ∧ year≤7 ∧ spoil

theorem scopeOfTheQuestion (year : Nat) (spoil : Prop) : broad rav year ∧ ¬narrow year spoil ↔ 1≤year ∧ year≤7 ∧ ¬spoil := by
  unfold broad narrow at *
  grind

theorem twoReadingsOfUncertainty (year : Nat) (spoil : Prop) : 1≤year → (¬narrow year spoil ↔ 7<year ∨ (broad rav year ∧ ¬spoil)) := by
  unfold broad narrow at *
  grind

end Talmud.SevenYearException
