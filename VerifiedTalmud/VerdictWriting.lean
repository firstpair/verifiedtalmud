import VerifiedTalmud.Catalog

namespace Talmud.VerdictWriting
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:10:1–2.
MODELING: Fix a favorable majority verdict. Count the favorable entries under collective writing and personal recording, excluding subsequent oral disclosure. -/

def recorded (p : Person) (forCount against : Nat) := if p=«rabbi-yochanan-b-napacha» then forCount+against else forCount

theorem gap (a b : Nat) : recorded «rabbi-yochanan-b-napacha» a b-recorded «rabbi-shimon-b-lakish» a b=b := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [recorded,ne]

theorem majority (a b : Nat) (h : b<a) : recorded «rabbi-yochanan-b-napacha» a b<2*recorded «rabbi-shimon-b-lakish» a b := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [recorded,ne]; omega

end Talmud.VerdictWriting
