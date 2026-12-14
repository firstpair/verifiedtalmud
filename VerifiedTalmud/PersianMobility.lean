import VerifiedTalmud.Catalog

namespace Talmud.PersianMobility
open Catalog

/- SOURCE: Shabbat 94a:4.
MODELING: Model the mobility distinction in Yohanan's report about Natan. Take a positive unassisted run as evidence of capacity, not a population claim. -/

def qualification (p : Person) (bound : Prop) (able : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (bound → ¬able)

def evidence (distance : Nat) (able : Prop) := 0<distance → able

theorem rulingOutIncapacity (distance : Nat) (bound : Prop) (able : Prop) : qualification «rabbi-yochanan-b-napacha» bound able → evidence distance able → distance=3 → ¬bound := by
  unfold qualification evidence at *
  grind

theorem limitOfInference  : qualification «rabbi-yochanan-b-napacha» False True ∧ evidence 0 True ∧ qualification «rabbi-yochanan-b-napacha» True False ∧ evidence 0 False := by
  unfold qualification evidence at *
  grind

end Talmud.PersianMobility
