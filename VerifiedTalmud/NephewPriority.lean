import VerifiedTalmud.Catalog

namespace Talmud.NephewPriority
open Catalog
set_option autoImplicit false

def candidates (p : Person) (sons daughters : Nat) :=
  if p = «rav-sheshet» ∧ sons ≠ 0 then sons else sons+daughters

theorem test (s d : Nat) :
    candidates «rav-sheshet» s d < candidates «rabbi-zechariah-b-hakatzav» s d ↔
    0 < s ∧ 0 < d := by
  have h : «rav-sheshet» ≠ «rabbi-zechariah-b-hakatzav» := by decide
  unfold candidates
  grind

theorem firstSon (d : Nat) :
    candidates «rav-sheshet» 1 d < candidates «rav-sheshet» 0 d ↔ 2 ≤ d := by
  unfold candidates at *
  grind

end Talmud.NephewPriority
