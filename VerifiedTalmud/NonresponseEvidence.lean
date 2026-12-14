import VerifiedTalmud.Catalog

namespace Talmud.NonresponseEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:5:3.
MODELING: Combine Isaac's suggested obstacle to a response with the possibility of unobservable suspension. Witnesses means their report is true and the obstacle therefore present. -/

def obstacles (barred : Prop) (merit : Prop) (sign : Prop) := (barred ∨ merit) → ¬sign

def account (barred : Prop) (witnesses : Prop) := witnesses → barred

theorem nonresponse (barred : Prop) (merit : Prop) (sign : Prop) (witnesses : Prop) : obstacles barred merit sign → account barred witnesses → witnesses → ¬sign := by
  unfold obstacles account at *
  grind

theorem oppositeObservation (barred : Prop) (merit : Prop) (sign : Prop) (witnesses : Prop) : obstacles barred merit sign → account barred witnesses → sign → ¬merit ∧ ¬barred ∧ ¬witnesses := by
  unfold obstacles account at *
  grind

end Talmud.NonresponseEvidence
