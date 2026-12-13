import VerifiedTalmud.Catalog

namespace Talmud.EraDurations
open Catalog
set_option autoImplicit false

def duration (p : Person) (c n t e : Nat) := p=«shmuel-(amora)» ∧ e=t-c ∨ p=«rav-nahman-b-yitzhak» ∧ e=t-n

theorem gap (c n t a b : Nat) (h : c≤n) (j : n≤t) (x : duration «shmuel-(amora)» c n t a) (y : duration «rav-nahman-b-yitzhak» c n t b) : a=b+(n-c) ∧ (a=b ↔ c=n) := by
  have distinct : «shmuel-(amora)» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold duration at *
  grind

theorem seven (c n t : Nat) (h : c<n) : ¬(duration «shmuel-(amora)» c n t 7000 ∧ duration «rav-nahman-b-yitzhak» c n t 7000) := by
  have distinct : «shmuel-(amora)» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold duration at *
  grind

end Talmud.EraDurations
