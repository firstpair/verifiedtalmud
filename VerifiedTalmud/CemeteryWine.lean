import VerifiedTalmud.Catalog

namespace Talmud.CemeteryWine
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:4:1–2.
MODELING: Retain only wine, explicit in both cemetery reports. Count separately warned occasions eligible under each view. -/

def count (p : Person) (n : Nat) := if p=«rabbi-yochanan-b-napacha» then n else 0

theorem gap (n : Nat) : count «rabbi-yochanan-b-napacha» n ≠ count «rabbi-shimon-b-lakish» n ↔ n>0 := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [count,ne] <;> omega

theorem sumGap (a b : Nat) : count «rabbi-yochanan-b-napacha» (a+b)-count «rabbi-shimon-b-lakish» (a+b)=a+b := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [count,ne]

end Talmud.CemeteryWine
