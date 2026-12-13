import VerifiedTalmud.Catalog

namespace Talmud.ObligorDoubt
open Catalog

/- SOURCE: Bekhorot 48a:5–6.
MODELING: Assume one of two namesakes owes the amount. Model Jeremiah’s either-share inference by adequate security on both sides and Rava’s objection by requiring an actionable personal claim. -/

def support (p : Person) (a b debt : Nat) (personal : Prop) :=
 (p=«rabbi-yirmeyah» ∧ debt≤a ∧ debt≤b) ∨ (p=rava ∧ debt≤a ∧ debt≤b ∧ personal)

theorem gap (a b d : Nat) (c : Prop) : support «rabbi-yirmeyah» a b d c ∧ ¬support rava a b d c ↔ d≤min a b ∧ ¬c := by
  have ne : «rabbi-yirmeyah» ≠ rava := by decide
  unfold support; grind

theorem bound (a b d : Nat) (c : Prop) (k : support «rabbi-yirmeyah» a b d c) : 2*d≤a+b := by
  unfold support at *
  grind

end Talmud.ObligorDoubt
