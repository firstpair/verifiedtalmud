import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:7-8. Two reports about Rabbi Yohanan yield conflicting requirements for remaining liver.
MODEL: Use positive integral units for an olive-bulk k. Switch between the express threshold and the inference from an anonymous mishna without combining the two traditions.
-/
namespace Talmud.LiverRemainderReports
open Catalog

def test (v : Person) (r : Prop) (k n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<k ∧ 0<n ∧ (r → k≤n))

theorem criterion (k n : Nat) :
    test «rabbi-yochanan-b-napacha» False k n ∧ ¬test «rabbi-yochanan-b-napacha» True k n ↔ 0<n ∧ n<k := by
  simp [test] at * <;> omega

theorem boundary (k n m : Nat) (q : test «rabbi-yochanan-b-napacha» False k n) :
    test «rabbi-yochanan-b-napacha» True k (n+m) ↔ k-n≤m ∧ test «rabbi-yochanan-b-napacha» False k (n+m) := by
  simp [test] at * <;> omega

end Talmud.LiverRemainderReports
