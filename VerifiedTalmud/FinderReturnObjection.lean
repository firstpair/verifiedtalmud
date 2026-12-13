import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 105b:13. Samuel’s father answers the demand for an earlier return by distinguishing discovery from knowing the owner.
MODEL: Let f be discovery, k identification and t the time of the demand. Test ignorance before identification only, without deciding any general finder obligation.
-/
namespace Talmud.FinderReturnObjection
open Catalog

def test (v : Person) (f k t : Nat) := v=«avuha-di-shmuel» ∧ (f≤t ∧ t<k)

theorem criterion (f k t : Nat) (q : test «avuha-di-shmuel» f k t) :
    f<k ∧ k-f=(t-f)+(k-t) := by
  simp [test] at * <;> grind

theorem boundary (f k t d : Nat) (q : test «avuha-di-shmuel» f k t) :
    test «avuha-di-shmuel» f k (t+d) ↔ d<k-t := by
  simp [test] at * <;> grind

end Talmud.FinderReturnObjection
