import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 8a:4-6. Rabbi Meir and the joint view of Rabbi Elazar and Rabbi Shimon use different main flock seasons.
MODEL: Count months from Adar as zero through Tishrei as six. Model the predominant season in each reading with a five-month birth lag and the boundary following births. Ignore early and late exceptions.
-/
namespace Talmud.FlockCalendarOffset
open Catalog

def test (v : Person) (c b n : Nat) := (v=«rabbi-meir» ∧ c=0 ∨ v=«shimon-bar-yochai» ∧ c=1) ∧ b=c+5 ∧ n=b+1

theorem criterion (c b n d e m : Nat) (h : test «rabbi-meir» c b n) (k : test «shimon-bar-yochai» d e m) :
    d=c+1 ∧ e=b+1 ∧ m=n+1 := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c b n d e m : Nat) (h : test «rabbi-meir» c b n) (k : test «shimon-bar-yochai» d e m) (x : Nat) :
    (n≤x ∧ x<m) ↔ x=e := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FlockCalendarOffset
