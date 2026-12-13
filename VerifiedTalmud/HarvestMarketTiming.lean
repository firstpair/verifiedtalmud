import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 90b:6. Shmuel waits and charges the early price, his father sells early at that same price.
MODEL: Measure both the absolute charge and the discount against the then current price. Treat early sale’s market effect as a separate claim.
-/
namespace Talmud.HarvestMarketTiming
open Catalog

def test (v : Person) (e l p d : Nat) := e≤l ∧ p=e ∧ (v=«shmuel-(amora)» ∧ p+d=l ∨ v=«avuha-di-shmuel» ∧ d=0)

theorem criterion (e l p d : Nat) (h : test «shmuel-(amora)» e l p d) :
    test «avuha-di-shmuel» e l p 0 ∧ (d>0 ↔ e<l) := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

theorem boundary (e l p d : Nat) :
    test «shmuel-(amora)» e l p d ∧ test «avuha-di-shmuel» e l p d ↔ l=e ∧ p=e ∧ d=0 := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

end Talmud.HarvestMarketTiming
