import VerifiedTalmud.Catalog
/-! SOURCE Pesachim 58b:3–7. DISPUTE Use the reconstruction about an ordinary Sabbath. MODELING Measure half-hours from the beginning of the day. Require the daily offering to follow both previous services strictly. -/
namespace Talmud.SabbathOrder
open Catalog

def sequenceWords : List String := ["מוספין", "בשש", "ובזיכין", "בז'", "ועביד", "ליה", "לתמיד", "בז'", "ומחצה"]

def order (p : Person) (musaf bowls daily : Nat) :=
  p = «rabbi-akiva» ∧ musaf = 12 ∧ bowls = 14 ∧ musaf < bowls ∧ bowls < daily
theorem lowerBound (m b d : Nat) (h : order «rabbi-akiva» m b d) : 15 ≤ d := by
  unfold order at h
  omega
theorem earliest (m b d : Nat) :
    order «rabbi-akiva» m b d ∧ ¬order «rabbi-akiva» m b (d-1) ↔ m = 12 ∧ b = 14 ∧ d = 15 := by
  simp only [order,true_and]
  omega
def ordinary (p : Person) (t : Nat) := p = «rabbi-yishmael-b-elisha» ∧ t = 17 ∨ p = «rabbi-akiva» ∧ t = 15
theorem gap (a b : Nat) (x : ordinary «rabbi-yishmael-b-elisha» a) (y : ordinary «rabbi-akiva» b) : a = b + 2 := by
  simp [ordinary,show «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» by decide,show «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» by decide] at x y
  omega
theorem notUnique : order «rabbi-akiva» 12 14 15 ∧ order «rabbi-akiva» 12 14 17 := by unfold order; decide

end Talmud.SabbathOrder
