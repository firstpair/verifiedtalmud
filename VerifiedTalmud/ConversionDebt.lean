import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:5:7. The later explicit gentile-borrower clause distinguishes when debt was fixed. Bar Kappara retains interest.
MODEL: principal and accrued interest are held fixed. The opening clause has a conflicting formulation.
-/
namespace Talmud.ConversionDebt
open Catalog

def firstRule (before : Bool) (p i : Nat) := if before then p+i else p
def collects (v : Person) (p i n : Nat) := v = «bar-kappara» ∧ n = p+i

theorem difference (b : Bool) (p i n : Nat) (h : collects «bar-kappara» p i n) :
    firstRule b p i ≤ n ∧ (firstRule b p i < n ↔ b=false ∧ 0<i) := by
  unfold collects at h
  cases b <;> simp [firstRule] <;> omega

theorem uniqueCorrection (p i n : Nat) :
    (firstRule false p i + n = firstRule true p i) ↔
      collects «bar-kappara» p i (p+n) := by
  simp [firstRule,collects]

end Talmud.ConversionDebt
