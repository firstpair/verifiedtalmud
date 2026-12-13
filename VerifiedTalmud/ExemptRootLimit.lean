import VerifiedTalmud.Catalog

namespace Talmud.ExemptRootLimit
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:1:18.
MODELING: Apply the scope restriction on the exempt root principle in Yohanan's name. Compare an old root crossing ownership with a root entering the Land. Test only support from this principle. -/

def broad (p : Person) (exemptRoot : Prop) := p=«rabbi-yochanan-b-napacha» ∧ exemptRoot

def narrow (exemptRoot : Prop) (oldRoot : Prop) (geography : Prop) := exemptRoot ∧ oldRoot ∧ ¬geography

theorem limitOfTransfer (exemptRoot : Prop) (oldRoot : Prop) (geography : Prop) : broad «rabbi-yochanan-b-napacha» exemptRoot ∧ ¬narrow exemptRoot oldRoot geography ↔ exemptRoot ∧ (¬oldRoot ∨ geography) := by
  unfold broad narrow at *
  grind

theorem changingTheBoundary (exemptRoot : Prop) (oldRoot : Prop) : ¬(narrow exemptRoot oldRoot True ↔ narrow exemptRoot oldRoot False) ↔ broad «rabbi-yochanan-b-napacha» exemptRoot ∧ oldRoot := by
  unfold broad narrow at *
  grind

end Talmud.ExemptRootLimit
