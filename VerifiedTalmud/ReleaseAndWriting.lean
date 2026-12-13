import VerifiedTalmud.Catalog
import VerifiedTalmud.Yevamot
/-! 42a:1–4. Compare the alternative origins of the waiting period for a writ of divorce. The date of writing is zero. Measure delay following delivery using the same truncated subtraction as in the preceding discussion of ḥalitza. -/
namespace Talmud.ReleaseAndWriting
open Catalog

open Yevamot
def waits (who : Person) (term lag days : Nat) :=
  (who = «rav» ∧ days = term) ∨ (who = «shmuel-(amora)» ∧ days = remaining term lag)

theorem discrepancy (n d a b : Nat) (hr : waits «rav» n d a) (hs : waits «shmuel-(amora)» n d b) :
    a - b = min d n ∧ d+b = max d n := by
  have sep : «rav» ≠ «shmuel-(amora)» := by decide
  simp [waits,sep, Ne.symm sep] at hr hs
  rw [hr,hs]
  exact ⟨restart_excess n d,death_origin n d⟩

theorem agreement (n d a b : Nat) (pos : n > 0)
    (hr : waits «rav» n d a) (hs : waits «shmuel-(amora)» n d b) : a = b ↔ d = 0 := by
  have h := discrepancy n d a b hr hs
  have sep : «rav» ≠ «shmuel-(amora)» := by decide
  simp [waits,sep] at hr
  omega

theorem noWait (n d : Nat) : waits «shmuel-(amora)» n d 0 ↔ n ≤ d := by
  simp [waits,remaining,show «shmuel-(amora)» ≠ «rav» by decide]
  omega

end Talmud.ReleaseAndWriting
