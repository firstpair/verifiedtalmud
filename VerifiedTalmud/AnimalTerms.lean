import VerifiedTalmud.Catalog

namespace Talmud.AnimalTerms
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:4:4–6.
MODELING: Represent Symmachos’s two classes by the Hebrew labels גודרות and אתונות, without resolving the translation of the first. Measure completed months and treat the point of completion as outside the term. The adjacent monetary examples are independent. Test an arithmetic hypothesis only, a midpoint interpretation of both negligent payments. -/

def active (p : Person) (long : Bool) (months : Nat) :=
  p = «sumkhos» ∧ months < (if long then 24 else 12)

theorem interval (m : Nat) :
    (active «sumkhos» true m ∧ ¬ active «sumkhos» false m) ↔
    12 ≤ m ∧ m < 24 := by
  simp [active]
  <;> omega

theorem remaining (m : Nat) (h : active «sumkhos» false m) :
    24-m = (12-m)+12 := by
  simp [active] at h
  omega

theorem extension (m k : Nat) :
    ¬ active «sumkhos» true (m+k) ↔ 24-m ≤ k := by
  simp [active] at *
  <;> omega

theorem interpolation (mina gold : Nat) :
    (2 * (6 * gold) = mina + 200 ∧ 2 * (3 * gold) = mina + 50) ↔
      mina = 100 ∧ gold = 25 := by
  omega

end Talmud.AnimalTerms
