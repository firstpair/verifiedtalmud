import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 85a:1-2. Samuel excludes rescue from the ordinary majority inference while Rav Pappa identifies a dietary application.
MODEL: For a foundling in the case of uncertainty compare the dietary use of a strict non-Israelite majority with the proposed application of that majority to rescue. Flag d marks evidence for the stated dietary exception, r a decision to rescue. No inference about diet at a tie.
-/
namespace Talmud.FoundlingMajorityDomain
open Catalog

def test (v w : Person) (d r : Prop) (n i : Nat) := v=«shmuel-(amora)» ∧ w=«rav-pappa» ∧ ((d ↔ i<n) ∧ r)

theorem criterion (n i : Nat) :
    test «shmuel-(amora)» «rav-pappa» True True n i ∧ ¬test «shmuel-(amora)» «rav-pappa» True False n i ↔ 2*i<n+i := by
  simp [test,«shmuel-(amora)»,«rav-pappa»] at * <;> grind

theorem boundary (n i k : Nat) :
    test «shmuel-(amora)» «rav-pappa» False True n (i+k) ↔ n-i≤k := by
  simp [test,«shmuel-(amora)»,«rav-pappa»] at * <;> grind

end Talmud.FoundlingMajorityDomain
