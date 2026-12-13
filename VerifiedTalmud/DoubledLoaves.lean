import VerifiedTalmud.Catalog

namespace Talmud.DoubledLoaves
open Catalog

/- SOURCE: Menachot 48a:7–8.
MODELING: Zeira’s explicit selection distinguishes forty of eighty from an unspecified doubled batch under Yohanan. Count repeated batches with no transfer between them. -/

def accepted (p : Person) (specified : Bool) (n : Nat) := if p=«rabbi-yochanan-b-napacha» ∧ specified=true then 40*n else 0

theorem halfCount (n : Nat) : 2*accepted «rabbi-yochanan-b-napacha» true n=80*n := by
  simp [accepted]; omega

theorem distinguish (n : Nat) : accepted «rabbi-yochanan-b-napacha» true n ≠ accepted «rabbi-yochanan-b-napacha» false n ↔ n>0 := by
  simp [accepted]; omega

end Talmud.DoubledLoaves
