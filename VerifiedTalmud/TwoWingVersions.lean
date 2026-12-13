import VerifiedTalmud.Catalog

namespace Talmud.TwoWingVersions
open Catalog

/- SOURCE: Chullin 52a:3–4.
MODELING: For one or two immobilized wings, compare the locations of disagreement in the two reports. Use the closing decision as an independent check on each account. -/

def firstAshi (p : Person) (wings : Nat) := p=«rav-ashi» ∧ 1≤wings ∧ wings≤2

def firstAmemar (p : Person) (wings : Nat) := p=«amemar» ∧ wings=1

def secondAshi (p : Person) (wings : Nat) := p=«rav-ashi» ∧ wings=1

def secondAmemarBar (p : Person) (wings : Nat) := p=«amemar» ∧ 1≤wings ∧ wings≤2

def finalRule (wings : Nat) := wings=1

theorem reconstructedAlignment (wings : Nat) : 1≤wings → wings≤2 → (firstAmemar «amemar» wings ↔ finalRule wings) ∧ (secondAshi «rav-ashi» wings ↔ finalRule wings) := by
  unfold firstAmemar secondAshi finalRule at *
  grind

theorem disagreementShifts (wings : Nat) : 1≤wings → wings≤2 → ((firstAshi «rav-ashi» wings ∧ ¬firstAmemar «amemar» wings) ↔ ¬(secondAshi «rav-ashi» wings ∧ secondAmemarBar «amemar» wings)) := by
  unfold firstAshi firstAmemar secondAshi secondAmemarBar at *
  grind

end Talmud.TwoWingVersions
