import VerifiedTalmud.Catalog

namespace Talmud.ParvaMajority
open Catalog
set_option autoImplicit false

def accepts (speaker : Person) (permit oppose : Nat) (precedent : Prop) :=
  (speaker = «rabbi-hiyya-parvaah» ∧ oppose < permit) ∨
  (speaker = «rav-zevid» ∧ precedent)

theorem disagreement (a b : Nat) (r : Prop) :
    accepts «rabbi-hiyya-parvaah» a b r ∧ ¬accepts «rav-zevid» a b r ↔
    b < a ∧ ¬r := by
  simp [accepts,show «rabbi-hiyya-parvaah» ≠ «rav-zevid» by decide,
    show «rav-zevid» ≠ «rabbi-hiyya-parvaah» by decide]

theorem sensitivity (lost : Nat) :
    accepts «rabbi-hiyya-parvaah» (2-lost) 1 False ∧
    ¬accepts «rav-zevid» (2-lost) 1 False ↔ lost = 0 := by
  rw [disagreement]
  simp
  omega

end Talmud.ParvaMajority
