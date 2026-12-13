import VerifiedTalmud.Catalog
/-! 52a:19. APPLICATION Wine taken without payment at four rises to six. Model the orphan’s protected interest under the cited rule. -/
namespace Talmud.OrphanWineIncrease
open Catalog

def price (p : Person) (paid : Bool) (n : Nat) :=
  if p = «shmuel-(amora)» ∧ paid = false then 6*n else 4*n

theorem difference (n : Nat) : price «shmuel-(amora)» false n - price «shmuel-(amora)» true n = 2*n := by
  simp [price]; omega

theorem recover (n m : Nat) : price «shmuel-(amora)» false n = price «shmuel-(amora)» true m ↔ 3*n = 2*m := by
  simp [price]; omega

end Talmud.OrphanWineIncrease
