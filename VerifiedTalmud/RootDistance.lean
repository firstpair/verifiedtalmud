import VerifiedTalmud.Catalog

namespace Talmud.RootDistance
open Catalog

/- SOURCE: Bava Batra 25b:11.
MODELING: Assume independent property ownership and the ordinary root-spread case. A positive earlier flag means established cistern priority. Test removal only, leaving payment and immediate harm aside. -/

def removeTree (p : Option Person) (large : Bool) (earlier : Prop) (d : Nat) :=
  p≠some «rabbi-yose-b-chalafta» ∧ earlier ∧ d < (if large then 50 else 25)

theorem band (e : Prop) (d : Nat) : (removeTree none true e d ∧ ¬removeTree (some «rabbi-yose-b-chalafta») true e d ∧ ¬removeTree none false e d) ↔ e ∧ 25≤d ∧ d<50 := by
  simp [removeTree] <;> grind

theorem robust (d : Nat) : (∀ b, removeTree none b True d ↔ removeTree (some «rabbi-yose-b-chalafta») b True d) ↔ 50≤d := by
  constructor
  · intro h; specialize h true; simp [removeTree] at h; omega
  · intro h b; cases b <;> simp [removeTree] <;> omega

end Talmud.RootDistance
