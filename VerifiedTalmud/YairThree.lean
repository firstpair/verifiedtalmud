import VerifiedTalmud.Catalog

namespace Talmud.YairThree
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 3:4:5.
MODELING: Joshua ben Yair reports Phineas ben Yair’s list of three. Count one cited reading per entry and one non-collective entry, the evil inclination. This tracks the textual list only. -/

def account (p : Person) (peoples : Nat) (dispositions : Nat) (proofs : Nat) := p=«rebbi-joshua-b-yair» ∧ peoples+dispositions=3 ∧ proofs=3

theorem thirdCategory (peoples : Nat) (dispositions : Nat) (proofs : Nat) : account «rebbi-joshua-b-yair» peoples dispositions proofs → peoples=2 → dispositions=1 ∧ proofs-peoples=1 := by
  unfold account at *
  grind

theorem variantGloss (peoples : Nat) (dispositions : Nat) (proofs : Nat) : account «rebbi-joshua-b-yair» peoples dispositions proofs → dispositions=1 → peoples+2>proofs := by
  unfold account at *
  grind

end Talmud.YairThree
