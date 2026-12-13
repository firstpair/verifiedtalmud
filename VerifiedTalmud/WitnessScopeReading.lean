import VerifiedTalmud.Catalog

namespace Talmud.WitnessScopeReading
open Catalog

/- SOURCE: Bava Metzia 3b:13–14.
MODELING: Compare the proposed inference from one witness with the objection limiting it to the very matter witnessed. The result concerns the logic of extension only. -/

def broad (oneOath : Prop) (twoPay : Prop) (twoOath : Prop) := oneOath ∧ twoPay → twoOath

def limited (oneOath : Prop) (twoPay : Prop) (sameMatter : Prop) (twoOath : Prop) := oneOath ∧ twoPay ∧ sameMatter → twoOath

theorem exceptionToTransfer (oneOath : Prop) (twoPay : Prop) (sameMatter : Prop) (twoOath : Prop) : limited oneOath twoPay sameMatter twoOath ∧ ¬broad oneOath twoPay twoOath ↔ oneOath ∧ twoPay ∧ ¬sameMatter ∧ ¬twoOath := by
  unfold broad limited at *
  grind

theorem noNegativeInference (oneOath : Prop) (twoPay : Prop) (sameMatter : Prop) : oneOath → twoPay → ¬sameMatter → limited oneOath twoPay sameMatter True ∧ limited oneOath twoPay sameMatter False := by
  unfold limited at *
  grind

end Talmud.WitnessScopeReading
