import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:5:3. Rabbi Yehuda ben Beteira gives a five-kind minimum for a frankincense bundle with buyer qualifications following.
MODEL: Model the bundle route only for mutually exclusive priest, doctor or trader roles, with a separate suspicion flag for traders. Two catalog entries share the name so no individual is assigned.
-/
namespace Talmud.IncenseBundleCustomer
open Catalog

def test (p d s : Prop) (n : Nat) := 5≤n ∧ ¬p ∧ (d ∨ ¬s)

theorem criterion (p d : Prop) (n : Nat) :
    test p d False n ∧ ¬test p d True n ↔ 5≤n ∧ ¬p ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (p d s : Prop) (n k : Nat) (h : test p d s (n+k)) :
    (test p d s n ↔ 5≤n) ∧ 5-n≤k := by
  simp [test] at * <;> grind

end Talmud.IncenseBundleCustomer
