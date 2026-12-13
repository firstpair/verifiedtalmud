import VerifiedTalmud.Catalog
/-! Bava Batra 91a:10–12. SOURCE: Rav identifies Ibzan with Boaz.
MODEL: retain the two catalog entries. Transfer the wedding count
only under the reported identification. External brides are spouses
of the sons already counted. Track invitations separately. -/
namespace Talmud.IbzanFeasts
open Catalog

def identification : List String := ["אבצן", "זה", "בעז"]
def total : List String := ["מאה", "ועשרים", "משתאות", "עשה", "בעז", "לבניו"]

def weddings (via authority judge host : Person) (sons daughters : Nat) :=
  via = «rabbah-b-rav-huna» ∧ authority = «rav» ∧ judge = «ibzan» ∧ host = «boaz» ∧ sons = 30 ∧ daughters = 30

def occasions (s d : Nat) := 2*(s+d)

theorem houses (s d : Nat) : occasions s d = (s+d)+(s+d) := by
  unfold occasions
  omega

theorem report (s d : Nat) (h : weddings «rabbah-b-rav-huna» «rav» «ibzan» «boaz» s d) :
    occasions s d = 120 := by
  simp [weddings] at h
  unfold occasions
  omega

theorem inverse (s d : Nat) :
    weddings «rabbah-b-rav-huna» «rav» «ibzan» «boaz» s d ↔ occasions s d = 120 ∧ s=d := by
  simp [weddings,occasions]
  omega

theorem excess (s d : Nat) (h : weddings «rabbah-b-rav-huna» «rav» «ibzan» «boaz» s d) :
    occasions s (d+s) = occasions s d + 60 := by
  simp [weddings] at h
  unfold occasions
  omega

theorem recoverChildren (s d n : Nat) (h : weddings «rabbah-b-rav-huna» «rav» «ibzan» «boaz» s d) :
    n+n = occasions s d ↔ n=60 := by
  rw [report _ _ h]
  omega

def absent (host guest : Person) (log : List Bool) :=
  host = «boaz» ∧ guest = «manoah» ∧ ∀ b ∈ log, b = false

theorem split (l r : List Bool) :
    absent «boaz» «manoah» (l++r) ↔ absent «boaz» «manoah» l ∧ absent «boaz» «manoah» r := by
  simp [absent]

theorem detect (l r : List Bool) :
    ¬ absent «boaz» «manoah» (l ++ true :: r) := by
  simp [absent]

end Talmud.IbzanFeasts
