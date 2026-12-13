import VerifiedTalmud.Catalog

namespace Talmud.TurnedGoods
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 3:4:1–3.
MODELING: Hezekiah qualifies the turning case by intent to acquire. Hold the public location fixed. Separate acquisition by turning from ensuing monetary responsibility for actual damage. Other grounds of title and liability are outside this case. -/

def title (p : Person) (turn intent : Prop) :=
  p = «rabbi-hizkiyah» ∧ turn ∧ intent
def liable (p : Person) (turn intent damage : Prop) :=
  title p turn intent ∧ damage

theorem narrowing (t i d : Prop) :
    ((t ∧ d) ∧ ¬liable «rabbi-hizkiyah» t i d) ↔ t ∧ d ∧ ¬i := by
  unfold liable title
  grind

theorem infer (t i d : Prop) (h : t ∧ i) :
    ¬liable «rabbi-hizkiyah» t i d ↔ ¬d := by
  unfold liable title
  grind

theorem notConverse :
    ¬∃ f : Prop → Prop, ∀ t i d, f (liable «rabbi-hizkiyah» t i d) ↔ title «rabbi-hizkiyah» t i := by
  rintro ⟨f,h⟩
  have a := h True True False
  have b := h True False True
  simp [liable,title] at a b
  contradiction

end Talmud.TurnedGoods
