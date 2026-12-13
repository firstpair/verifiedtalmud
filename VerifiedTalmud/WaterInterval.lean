import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:4:9. Yirmeyah’s instruction for large vessels uses three days from time to time.
MODEL: A day consists of 24 equal hours, start and end are elapsed hours. Only duration is modeled.
-/
namespace Talmud.WaterInterval
open Catalog

def elapsed (v : Person) (a b : Nat) :=
  v=«rabbi-yirmeyah» ∧ 72≤b-a

theorem calendar (i j : Nat) (_h : i<24) (_k : j<24) :
    elapsed «rabbi-yirmeyah» i (72+j) ↔ i≤j := by
  simp [elapsed]; omega

theorem short (i j : Nat) (h : i<24) (k : j<24) :
    ¬elapsed «rabbi-yirmeyah» i (48+j) ∧ elapsed «rabbi-yirmeyah» i (96+j) := by
  simp [elapsed]; omega

end Talmud.WaterInterval
