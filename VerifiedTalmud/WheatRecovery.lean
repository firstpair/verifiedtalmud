import VerifiedTalmud.Catalog

namespace Talmud.WheatRecovery
open Catalog

/- SOURCE: Bava Metzia 65a:3.
MODELING: Generalize the wheat example to integral market quantities and extra units delivered with the same payment. Model the two recovery rules without extending them to objects like the cloak. -/

def recover (p : Person) (market extra : Nat) :=
  if p=abaye then market else market+extra

theorem gap (m e : Nat) : recover rava m e - recover abaye m e = e := by
  have h : rava ≠ abaye := by decide
  simp [recover,h]

theorem splitCase (a b c d : Nat) (h : a+b=c+d) : recover rava a b = recover rava c d ∧ (recover abaye a b = recover abaye c d ↔ b=d) := by
  have ne : rava ≠ abaye := by decide
  simp [recover,ne]; omega

end Talmud.WheatRecovery
