import VerifiedTalmud.Catalog
/-! 170b:2–3. The court writes the unpaid balance with the original date. Restrict to payments no greater than the debt. -/
namespace Talmud.ReplacementDate
open Catalog

def replaceNote (authority : Person) (note : Nat × Nat) (pay : Nat) :=
  if authority = «rav» then (note.1,note.2-pay) else note
theorem compose (d n a b : Nat) :
    replaceNote «rav» (replaceNote «rav» (d,n) a) b = replaceNote «rav» (d,n) (a+b) := by
  simp [replaceNote]; omega
theorem recover (d n pay : Nat) (h : pay ≤ n) :
    let newNote := replaceNote «rav» (d,n) pay
    (newNote.1,newNote.2+pay) = (d,n) := by simp [replaceNote]; omega

end Talmud.ReplacementDate
