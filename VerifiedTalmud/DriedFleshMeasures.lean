import VerifiedTalmud.Catalog
/-! 56a:18. QUALIFICATION Fully dried material incapable of restoration by soaking. Distinguish the two legal measures. -/
namespace Talmud.DriedFleshMeasures
open Catalog

inductive Measure where | olive | decay deriving DecidableEq
def applies (p : Person) (m : Measure) := (p = «shmuel-(amora)» ∨ p = «rabbi-yose-b-chalafta») ∧ m = .decay

theorem support (m : Measure) : applies «shmuel-(amora)» m ↔ applies «rabbi-yose-b-chalafta» m := by simp [applies]

theorem change (m n : Measure) : (applies «shmuel-(amora)» m ∧ ¬applies «rabbi-yose-b-chalafta» n) ↔
    m = .decay ∧ n = .olive := by cases m <;> cases n <;> simp [applies]

end Talmud.DriedFleshMeasures
