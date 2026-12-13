import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 52a:4. Rabbi Abba treats a marriage settlement as an exception to Shmuel’s ordinary creditor comparison.
MODEL: Assume the full asset base and eligible enhancement are reachable up to the claim in the ordinary case. Ignore other exceptions.
-/
namespace Talmud.EnhancementExclusion
open Catalog

def test (v : Person) (base gain claim : Nat) := claim≤base+(if v=«shmuel-(amora)» then gain else 0)

theorem gap (b g c : Nat) :
    (test «shmuel-(amora)» b g c ∧ ¬test «rabbi-abba» b g c) ↔ 0<c-b ∧ c-b≤g := by
  simp [test,«shmuel-(amora)»,«rabbi-abba»] at * <;> omega

theorem allocation (b g c k : Nat) (h : k≤g) :
    (test «shmuel-(amora)» (b+k) (g-k) c ↔ test «shmuel-(amora)» b g c) ∧ (test «rabbi-abba» (b+k) (g-k) c ↔ c-b≤k) := by
  simp [test,«shmuel-(amora)»,«rabbi-abba»] at * <;> omega

end Talmud.EnhancementExclusion
