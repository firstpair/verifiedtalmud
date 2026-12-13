import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 2b:9. Shmuel identifies the court-reliance exemption with Rabbi Yehuda, contrasting the Sages’ liability.
MODEL: Count otherwise liable individual cases distinguished by acting independently or on the ruling. Exclude collective liabilities.
-/
namespace Talmud.IndividualRelianceOffering
open Catalog

def test (v w : Person) (i c n : Nat) := v=«shmuel-(amora)» ∧ w=«rabbi-yehudah-b-ilai» ∧ (n=i ∧ n≤i+c)

theorem criterion (i c n : Nat) (h : test «shmuel-(amora)» «rabbi-yehudah-b-ilai» i c n) :
    i+c-n=c ∧ (n=i+c ↔ c=0) := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i c n k : Nat) (h : test «shmuel-(amora)» «rabbi-yehudah-b-ilai» i c n) (q : k≤c) :
    test «shmuel-(amora)» «rabbi-yehudah-b-ilai» (i+k) (c-k) (n+k) ∧ (n+k=i+c ↔ k=c) := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.IndividualRelianceOffering
