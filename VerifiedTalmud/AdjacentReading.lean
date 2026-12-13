import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 62a:11-12. Rabbi reads reciprocal uses of al through adjacency after rejecting an interleaved arrangement.
MODEL: Represent two objects by separate positions in a row. Test the adjacency solution against strict vertical order on two single heights. Do not identify the disputed transmitter.
-/
namespace Talmud.AdjacentReading
open Catalog

def test (v : Person) (a b : Nat) := v=«rabi» ∧ (a+1=b ∨ b+1=a)

theorem symmetry (a b : Nat) :
    test «rabi» a b ↔ test «rabi» b a := by
  simp [test] at * <;> omega

theorem obstruction (a b : Nat) (h : test «rabi» a b) :
    (a<b ∨ b<a) ∧ ¬(a<b ∧ b<a) := by
  simp [test] at * <;> omega

theorem insertion (a b : Nat) (h : test «rabi» a b) (k : a<b) :
    ¬∃ c, test «rabi» a c ∧ test «rabi» c b := by
  rintro ⟨c,p,q⟩; unfold test at h p q; omega

end Talmud.AdjacentReading
