import VerifiedTalmud.Catalog

namespace Talmud.GenerationShift
open Catalog

/- SOURCE: Yevamot 22a:2–4.
MODELING: Ashi answers a question about generation counts. Count the wife in the upward count. In the descendant list parallel wording suppresses that extra unit even where the relationship derives from her. -/

def counted (p : Person) (up throughWife : Bool) (n : Nat) := if p=«rav-ashi» ∧ up=true ∧ throughWife=true then n+1 else n

theorem gap (n : Nat) : counted «rav-ashi» true true n=counted «rav-ashi» false true n+1 := by
  simp [counted]

theorem same (m n : Nat) : counted «rav-ashi» false true m=counted «rav-ashi» false false n ↔ m=n := by
  simp [counted]

end Talmud.GenerationShift
