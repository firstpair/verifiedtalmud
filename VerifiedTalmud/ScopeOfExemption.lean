import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 33a:2-3. Zevid reports Rava’s version applying Yose ben Ḥanina’s monetary distinction to the later case and a fortiori to the earlier.
MODEL: Compare only monetary liability across the two readings, counting cases and leaving the four separate heads of payment unpriced.
-/
namespace Talmud.ScopeOfExemption
open Catalog

def actionable (v : Option Person) (first second : Nat) :=
  first + if v=some «rav-zevid» then second else 0

theorem same (a b : Nat) :
    actionable (some «rav-zevid») a b=actionable none a b ↔ b=0 := by
  simp [actionable]

theorem identify (a b c d : Nat) (h : actionable (some «rav-zevid») a b=actionable (some «rav-zevid») c d) :
    actionable none a b < actionable none c d ↔ d<b := by
  simp [actionable] at *; omega

end Talmud.ScopeOfExemption
