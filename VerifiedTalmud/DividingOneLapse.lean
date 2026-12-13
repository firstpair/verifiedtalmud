import VerifiedTalmud.Catalog

namespace Talmud.DividingOneLapse
open Catalog

/- SOURCE: Keritot 2b:17–19.
MODELING: Rabbi Yohanan's division compares distinct categories under one lapse against the suggested single charge, restricting both to positive counts. -/

def divided (p : Person) (kinds : Nat) (count : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<kinds ∧ count=kinds

def combined (kinds : Nat) (count : Nat) := 0<kinds ∧ count=1

theorem agreementLimit (kinds : Nat) (count : Nat) : divided «rabbi-yochanan-b-napacha» kinds count ∧ combined kinds count ↔ kinds=1 ∧ count=1 := by
  unfold divided combined at *
  grind

theorem discriminatingCount (kinds : Nat) (count : Nat) : divided «rabbi-yochanan-b-napacha» kinds count ∨ combined kinds count → 1<count → divided «rabbi-yochanan-b-napacha» kinds count ∧ 1<kinds ∧ ¬combined kinds count := by
  unfold divided combined at *
  grind

end Talmud.DividingOneLapse
