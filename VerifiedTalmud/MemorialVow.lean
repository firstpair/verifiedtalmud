import VerifiedTalmud.Catalog

namespace Talmud.MemorialVow
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:1:6.
MODELING: Test whether comparison with a remembered day alone suffices in light of the prior-vow condition transmitted from Johanan and Rav. -/

def analogy (memory : Prop) (binding : Prop) := memory → binding

def condition (p : Person) (prior : Prop) (binding : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (binding → prior)

theorem missingPremise (memory : Prop) (prior : Prop) (binding : Prop) : condition «rabbi-yochanan-b-napacha» prior binding → analogy memory binding → memory → prior := by
  unfold analogy condition at *
  grind

theorem insufficientConverse (prior : Prop) : prior → condition «rabbi-yochanan-b-napacha» prior True ∧ condition «rabbi-yochanan-b-napacha» prior False := by
  unfold condition at *
  grind

end Talmud.MemorialVow
