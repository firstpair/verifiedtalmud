import VerifiedTalmud.Catalog

namespace Talmud.ThoughtAndAct
open Catalog

/- SOURCE: Shabbat 64a:22.
MODELING: Naḥman’s report offers thought as an answer to Moses’ question about atonement despite absence of a deed. Include only those two proposed grounds. -/

def thoughtAndAct (p : Person) (deed : Prop) (thought : Prop) (need : Prop) := p=«rav-nachman-b-yaakov» ∧ (need ↔ deed ∨ thought)

theorem criterion (thought : Prop) : thoughtAndAct «rav-nachman-b-yaakov» False thought True ↔ thought := by
  unfold thoughtAndAct at *
  grind

theorem consequence : thoughtAndAct «rav-nachman-b-yaakov» True True True ∧ thoughtAndAct «rav-nachman-b-yaakov» False True True := by
  unfold thoughtAndAct at *
  grind

end Talmud.ThoughtAndAct
