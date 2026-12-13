import VerifiedTalmud.Catalog

namespace Talmud.MixedWrits
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:5:1–2.
MODELING: In Elazar ben Yose’s challenge, two individually designated bills are mixed. Model giving both to each as ensuring each recipient gets the correct one, subject to designation from the start. -/

def secure (p : Person) (designated : Prop) (gotFirst : Prop) (gotSecond : Prop) := p=«rabbi-elazar-b-yose» ∧ (designated ∧ gotFirst ∧ gotSecond)

theorem criterion (designated : Prop) (gotFirst : Prop) (gotSecond : Prop) : secure «rabbi-elazar-b-yose» designated gotFirst True ∧ ¬secure «rabbi-elazar-b-yose» designated gotFirst gotSecond ↔ designated ∧ gotFirst ∧ ¬gotSecond := by
  unfold secure at *
  grind

theorem consequence (designated : Prop) (gotFirst : Prop) (gotSecond : Prop) (h : gotFirst ∧ gotSecond) : ¬secure «rabbi-elazar-b-yose» designated gotFirst gotSecond ↔ ¬designated := by
  unfold secure at *
  grind

end Talmud.MixedWrits
