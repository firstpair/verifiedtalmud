import VerifiedTalmud.Catalog

namespace Talmud.LodgingGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 2:3:1,9.
MODELING: Isolate the contribution of First Fruits to an overnight stay. Only two possible grounds are being compared. Jonah does not deny the independent offering ground. -/

def stay (reader : Person) (fruit offering : Prop) :=
  reader = «rabbi-yonah» ∧ (fruit ∨ offering)

theorem dependent (f o : Prop) :
    stay «rabbi-yonah» f o ∧ ¬ stay «rabbi-yonah» False o ↔ f ∧ ¬ o := by
  by_cases h : o <;> simp [stay,h]

theorem recover (o : Prop) :
    (∀ a b, (stay «rabbi-yonah» a o ↔ stay «rabbi-yonah» b o) → (a ↔ b)) ↔ ¬ o := by
  constructor
  · intro h t
    exact (h True False (by simp [stay,t])).mp trivial
  · intro h a b
    simp [stay,h]

theorem masked (f : Prop) :
    stay «rabbi-yonah» f True ∧ stay «rabbi-yonah» (¬ f) True := by
  simp [stay]

end Talmud.LodgingGrounds
