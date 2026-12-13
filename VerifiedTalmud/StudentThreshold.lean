import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 8:7:2. Rabbi's student at one dinar below the threshold, completion and subsequent spending. Compare simultaneous gifts in 8:7:1.
MODEL: Count unencumbered holdings in a positive integer number of subunits per dinar.
-/
namespace Talmud.StudentThreshold
open Catalog

def eligible (teacher : Person) (unit holdings : Nat) :=
  teacher = «rabi» ∧ holdings < 200*unit

theorem topping (u g : Nat) :
    eligible «rabi» u (199*u+g) ↔ g < u := by
  simp [eligible]; omega

theorem expense (u excess cost : Nat) (h : 0 < u) :
    eligible «rabi» u (200*u+excess-cost) ↔ excess < cost := by
  simp [eligible]; omega

theorem simultaneous (u a b : Nat) (h : 0 < u) :
    (eligible «rabi» u (199*u) ∧ ¬ eligible «rabi» u (199*u+a) ∧ 0 < b) ↔
      u ≤ a ∧ 0 < b := by
  simp [eligible]; omega

end Talmud.StudentThreshold
