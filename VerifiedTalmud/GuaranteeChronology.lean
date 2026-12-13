import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 176b:1-2. The conclusion distinguishes a guarantee at disbursement from a later one and exempts the court guarantee from acquisition.
MODEL: Only the additional acquisition requirement is modeled. At or after disbursement, and all other prerequisites fixed.
-/
namespace Talmud.GuaranteeChronology
open Catalog

def required (court : Prop) (loan promise : Nat) := ¬court ∧ loan<promise

theorem delay (c : Prop) (l t : Nat) :
    required c l (l+t) ↔ ¬c ∧ 0<t := by
  simp [required] at * <;> grind

theorem earlier (c : Prop) (l a b : Nat) :
    required c l (min a b) ↔ required c l a ∧ required c l b := by
  simp [required] at * <;> grind

end Talmud.GuaranteeChronology
