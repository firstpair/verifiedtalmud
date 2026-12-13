import VerifiedTalmud.Catalog
/-! 14a:5–8. DISPUTE Boolean true denotes a ritually pure recipient. Compare the two readings for otherwise eligible recipients. -/
namespace Talmud.PurityMap
open Catalog

def purify (p : Person) (wasPure : Bool) := if p = «rabbi-akiva» then !wasPure else true

theorem disagree (p : Person) (e : p ≠ «rabbi-akiva») (x : Bool) :
    purify «rabbi-akiva» x ≠ purify p x ↔ x = true := by cases x <;> simp [purify,e]

theorem recover (a b : Bool) : purify «rabbi-akiva» a = purify «rabbi-akiva» b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem contrast (p : Person) (e : p ≠ «rabbi-akiva») :
    purify p true = purify p false ∧ purify «rabbi-akiva» true ≠ purify «rabbi-akiva» false := by simp [purify,e]

end Talmud.PurityMap
