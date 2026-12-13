import VerifiedTalmud.Catalog

namespace Talmud.AddedExemption
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 19:3:4–5.
MODELING: Yohanan ben Dahavai reports Yehuda adding an exemption to the appearance list. The Gemara takes additive wording to retain the old exemptions. Keep the distinct Sabbath inclusion separate. -/

def addition (p : Person) (prior : Prop) (extra : Prop) := p=«yohanan-b-dahavai» ∧ extra ∧ (extra → prior)

def uniform (prior : Prop) (sabbath : Prop) := prior → ¬sabbath

theorem whyContextsMustDiffer (prior : Prop) (extra : Prop) (sabbath : Prop) : addition «yohanan-b-dahavai» prior extra → sabbath → ¬uniform prior sabbath := by
  unfold addition uniform at *
  grind

theorem rangeOfTheInference (prior : Prop) (extra : Prop) (sabbath : Prop) : addition «yohanan-b-dahavai» prior extra → (uniform prior sabbath ↔ ¬sabbath) := by
  unfold addition uniform at *
  grind

end Talmud.AddedExemption
