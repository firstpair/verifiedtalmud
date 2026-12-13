import VerifiedTalmud.Catalog

namespace Talmud.PublicBreach
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:4:5.
MODELING: Model the incentive explanation reported in Yohanan’s name. With a public hazard, suppose an owner either acts regardless or acts only if later rebuilding is permitted. No construction procedure is modeled. -/

def acts (p : Person) (independent conditional permission : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (independent ∨ (conditional ∧ permission))

theorem leverage (i c : Prop) :
    (acts «rabbi-yochanan-b-napacha» i c True ∧ ¬acts «rabbi-yochanan-b-napacha» i c False)
    ↔ c ∧ ¬i := by
  unfold acts
  grind

theorem necessary (i c : Prop) :
    (∀ b, acts «rabbi-yochanan-b-napacha» i c b → b) ↔ ¬i := by
  constructor
  · exact fun h k => h False ⟨rfl,.inl k⟩
  · unfold acts
    grind

theorem guarantee (b : Prop) :
    (∀ i c, i ∨ c → acts «rabbi-yochanan-b-napacha» i c b) ↔ b := by
  constructor
  · intro h
    simpa [acts] using h False True (.inr trivial)
  · unfold acts
    grind

end Talmud.PublicBreach
