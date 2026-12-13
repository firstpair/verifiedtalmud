import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 8:2:2. Rabbi accepts five kor reported by five brothers. The answer points to small contributions.
MODEL: Test five integral totals in a scale of u units per kor. Equal shares are not assumed.
-/
namespace Talmud.FiveBrothers
open Catalog

def testimony (v : Person) (a b c d e u : Nat) :=
  v=«rabi» ∧ a+b+c+d+e=5*u

theorem compensation (a b c d e u : Nat) (h : testimony «rabi» a b c d e u) (k : a<u) :
    u<b ∨ u<c ∨ u<d ∨ u<e := by
  simp [testimony] at h; omega

theorem rigid (a b c d e u : Nat) (h : testimony «rabi» a b c d e u) (k : a≤u ∧ b≤u ∧ c≤u ∧ d≤u ∧ e≤u) :
    a=u ∧ b=u ∧ c=u ∧ d=u ∧ e=u := by
  simp [testimony] at h; omega

end Talmud.FiveBrothers
