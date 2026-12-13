import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 15a:4. The objection to Rav's overlap in 15a:3–5.
MODEL: Give one day of credit in testing remaining time for growth. Compare with no credit.
-/
namespace Talmud.SharedSeventieth
open Catalog

def survives (v : Person) (credit : Bool) (n d m : Nat) :=
  m ≤ n - d + (if v = «rav» ∧ credit then 1 else 0)

theorem margin (n d m : Nat) (h : d ≤ n) :
    (survives «rav» true n d m ∧ ¬ survives «rav» false n d m) ↔
      n + 1 = m + d := by
  simp [survives]
  omega

theorem disputedDay (d : Nat) :
    (survives «rav» true 100 d 30 ∧ ¬ survives «rav» false 100 d 30) ↔
      d = 71 := by
  simp [survives]
  omega

end Talmud.SharedSeventieth
