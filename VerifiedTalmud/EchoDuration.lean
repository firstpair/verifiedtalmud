import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:5:2. Yose distinguishes “I also” after a hundred-day vow from expressly matching its duration.
MODEL: The bare amoraic Yose is indexed provisionally as Yose bar Zevida. Independently track two start dates and ask when their endpoints agree.
-/
namespace Talmud.EchoDuration
open Catalog

def endpoint (v : Person) (same : Bool) (start : Nat) :=
  start + if v=«rabbi-yose-b-zevida» ∧ !same then 30 else 100

theorem coincidence (a b : Nat) :
    endpoint «rabbi-yose-b-zevida» true a = endpoint «rabbi-yose-b-zevida» false b ↔ b=a+70 := by
  simp [endpoint] <;> omega

theorem gap (a : Nat) :
    endpoint «rabbi-yose-b-zevida» true a - endpoint «rabbi-yose-b-zevida» false a = 70 := by
  simp [endpoint] <;> omega

theorem identify (a b : Nat) (h : a≤b) (k : b<a+70) (s t : Bool)
    (e : endpoint «rabbi-yose-b-zevida» s a = endpoint «rabbi-yose-b-zevida» t b) :
    a=b ∧ s=t := by
  cases s <;> cases t <;> simp [endpoint] at * <;> omega

end Talmud.EchoDuration
