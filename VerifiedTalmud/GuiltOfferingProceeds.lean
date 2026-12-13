import VerifiedTalmud.Catalog
/-! 12a:14. DISPUTE The owner died or gained atonement elsewhere. Separate the sale from the later use of proceeds. -/
namespace Talmud.GuiltOfferingProceeds
open Catalog

inductive Outcome where | death | communal | individual deriving DecidableEq
def result (p : Option Person) : Outcome :=
  if p = some «rabbi-eliezer-b-hyrcanus» then .death else if p = some «rabbi-yehoshua-b-hananyah» then .individual else .communal

theorem sale :
    result none ≠ .death ∧ result (some «rabbi-yehoshua-b-hananyah») ≠ .death ∧ result none ≠ result (some «rabbi-yehoshua-b-hananyah») := by decide

theorem distinguish :
    [result none,result (some «rabbi-eliezer-b-hyrcanus»),result (some «rabbi-yehoshua-b-hananyah»)].Nodup := by decide

end Talmud.GuiltOfferingProceeds
