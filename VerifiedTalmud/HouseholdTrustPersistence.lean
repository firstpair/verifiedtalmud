import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39a:15-16. Shmuel’s teaching about a fellow’s wife is followed by a presumption continuing after death until suspicion.
MODEL: Start with trusted status. Use ordered dates for death, first suspicion and evaluation. Test only persistence of the initial presumption.
-/
namespace Talmud.HouseholdTrustPersistence
open Catalog

def test (v : Person) (d s t : Nat) := v=«shmuel-(amora)» ∧ (d≤t ∧ t<s)

theorem criterion (d s t : Nat) (h : test «shmuel-(amora)» d s t) :
    0<s-d ∧ t-d<s-d := by
  simp [test] at * <;> grind

theorem boundary (d s t k : Nat) (h : test «shmuel-(amora)» d s t) :
    test «shmuel-(amora)» d s (t+k) ↔ k<s-t := by
  simp [test] at * <;> grind

end Talmud.HouseholdTrustPersistence
