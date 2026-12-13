import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 24b:6-7. Rabbi Tarfon and Rabbi Akiva take opposite positions on a release document and the compromise distinguishes explicit from derived cases.
MODEL: For already qualifying cases count explicit and derived claims separately. Compare the compromise’s document count to the uniform rulings on the same docket.
-/
namespace Talmud.ManumissionDocumentSplit
open Catalog

def test (v : Person) (e d n : Nat) := v=«rabbi-tarfon» ∧ n=0 ∨ v=«rabbi-akiva» ∧ n=e+d

theorem criterion (e d n m : Nat) (h : test «rabbi-tarfon» e d n) (q : test «rabbi-akiva» e d m) :
    n≤d ∧ d≤m ∧ m-d=e := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (e d : Nat) :
    ¬test «rabbi-tarfon» e d d ∧ ¬test «rabbi-akiva» e d d ↔ 0<e ∧ 0<d := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.ManumissionDocumentSplit
