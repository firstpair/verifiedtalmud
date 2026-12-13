import VerifiedTalmud.Catalog

namespace Talmud.WorkforceGrace
open Catalog

/- SOURCE: Berakhot 46a:11.
MODELING: Use Rav Nahman’s reconciliation. Workers combine two blessings, and the introductory summons when counted contributes one. Restrict to the two lists compared. -/

def total (p : Person) (worker summons : Bool) := if p=«rav-nachman-b-yaakov» then (if worker then 2 else 3) + (if summons then 1 else 0) else 0

theorem middle (w s : Bool) : total «rav-nachman-b-yaakov» w s=3 ↔ w=s := by
  cases w <;> cases s <;> decide

theorem ambiguity (a b c d : Bool) (h : total «rav-nachman-b-yaakov» a b=total «rav-nachman-b-yaakov» c d) (k : a≠c ∨ b≠d) : total «rav-nachman-b-yaakov» a b=3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [total]

end Talmud.WorkforceGrace
