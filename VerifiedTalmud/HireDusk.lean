import VerifiedTalmud.Catalog

namespace Talmud.HireDusk
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 9:10:1–2.
MODELING: For a day hire count ticks since nightfall and assume immediate settlement on payment. Samuel locates the first breach at morning. No assertion about later recurring breaches or Dosa’s challenge. -/

def breached (p : Person) (night payment now : Nat) :=
 p=«shmuel-(amora)» ∧ night ≤ now ∧ night ≤ payment

theorem edge (n t : Nat) (h : 0<n) : ¬breached «shmuel-(amora)» n t n ∧ breached «shmuel-(amora)» n (t+1) n ↔ t=n-1 := by
  unfold breached at *
  grind

theorem before (n t : Nat) : (∀ pay, ¬breached «shmuel-(amora)» n pay t) ↔ t<n := by
  unfold breached
  constructor
  · intro h; specialize h n; grind
  · grind

end Talmud.HireDusk
