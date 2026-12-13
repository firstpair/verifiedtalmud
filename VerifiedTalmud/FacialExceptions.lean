import VerifiedTalmud.Catalog

namespace Talmud.FacialExceptions
open Catalog
set_option autoImplicit false

def excepted (p : Person) (face king bride postpartum : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ ((face ∧ (king ∨ bride)) ∨ (¬face ∧ postpartum))

theorem bothActs (k b c : Prop) :
    (excepted «rabbi-eliezer-b-hyrcanus» True k b c ∧ excepted «rabbi-eliezer-b-hyrcanus» False k b c) ↔
    (k ∨ b) ∧ c := by
  simp [excepted]

theorem neitherAct (k b c : Prop) :
    (¬excepted «rabbi-eliezer-b-hyrcanus» True k b c ∧ ¬excepted «rabbi-eliezer-b-hyrcanus» False k b c) ↔
    ¬k ∧ ¬b ∧ ¬c := by
  unfold excepted
  grind

end Talmud.FacialExceptions
