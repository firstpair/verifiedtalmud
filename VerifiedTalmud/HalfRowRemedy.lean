import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:8:5. Hisda gives two options for a half-row before a second row may begin.
MODEL: test feasibility with separate capacities for removing and filling. Each occupied or vacant place counts once.
-/
namespace Talmud.HalfRowRemedy
open Catalog

def possible (v : Person) (size planted remove fill : Nat) :=
  v = «rav-chisda» ∧ (planted ≤ remove ∨ size ≤ planted+fill)

theorem half (n r f : Nat) :
    possible «rav-chisda» (2*n) n r f ↔ n ≤ max r f := by
  simp [possible]
  omega

theorem miscount (n r f : Nat) :
    (n ≤ r+f ∧ ¬possible «rav-chisda» (2*n) n r f) ↔
      max r f < n ∧ n ≤ r+f := by
  rw [half]
  omega

theorem singleChoice (n r f : Nat) (h : r+f=n) (p : 0<n) :
    possible «rav-chisda» (2*n) n r f ↔ r=0 ∨ f=0 := by
  rw [half]
  omega

end Talmud.HalfRowRemedy
