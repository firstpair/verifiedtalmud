import VerifiedTalmud.Catalog

namespace Talmud.TerumaException
open Catalog

/- SOURCE: Chullin 35a:4–6.
MODELING: Compare the general inference about ordinary food with Rami's countercase and the suggested exception for the teruma standard. Excluded refers to the eater's access. -/

def initial (consecrated : Prop) (excluded : Prop) := excluded → consecrated

def exceptionRule (consecrated : Prop) (teruma : Prop) (excluded : Prop) := excluded → consecrated ∨ teruma

def objection (p : Person) (consecrated : Prop) (excluded : Prop) := p=«rami-b-hama» ∧ excluded ∧ ¬consecrated

theorem refutation (consecrated : Prop) (excluded : Prop) : objection «rami-b-hama» consecrated excluded → ¬initial consecrated excluded := by
  unfold initial objection at *
  grind

theorem boundaryOfRepair (consecrated : Prop) (teruma : Prop) (excluded : Prop) : objection «rami-b-hama» consecrated excluded → (exceptionRule consecrated teruma excluded ↔ teruma) := by
  unfold exceptionRule objection at *
  grind

end Talmud.TerumaException
