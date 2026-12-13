import VerifiedTalmud.Catalog

namespace Talmud.UtensilCubits
open Catalog

/- SOURCE: Menachot 97b:1–2.
MODELING: Compare ordinary vessel cubits only, excluding the shared special altar. Count whole handbreadths. -/

def width (p : Person) (n : Nat) := if p=«rabbi-meir» then 6*n else 5*n

theorem gap (n : Nat) : width «rabbi-meir» n-width «rabbi-yehudah-b-ilai» n=n := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [width,ne]; omega

theorem scale (n : Nat) : width «rabbi-meir» (5*n)=width «rabbi-yehudah-b-ilai» (6*n) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [width,ne]; omega

end Talmud.UtensilCubits
