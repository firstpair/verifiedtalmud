import VerifiedTalmud.Catalog

namespace Talmud.PinehasOffice
open Catalog

/- SOURCE: Zevachim 101b:10–13.
MODELING: Compare proposed onsets for Pinehas’s priesthood at the earlier covenant episode or the later peacemaking. Use ordered event indices rather than assuming historical dates. The later reading distinguishes blessing from office. -/

def serving (subject speaker : Person) (early peace now : Nat) :=
 subject=«pinchas» ∧ ((speaker=«rabbi-elazar-b-pedat» ∧ early≤now) ∨ (speaker=«rav-ashi» ∧ peace≤now))

theorem gap (a b n : Nat) : serving «pinchas» «rabbi-elazar-b-pedat» a b n ∧ ¬serving «pinchas» «rav-ashi» a b n ↔ a≤n ∧ n<b := by
  have ne : «rabbi-elazar-b-pedat»≠«rav-ashi» := by decide
  unfold serving; grind

theorem ordering (a b n : Nat) (h : a≤b) (k : serving «pinchas» «rav-ashi» a b n) : serving «pinchas» «rabbi-elazar-b-pedat» a b n := by
  unfold serving at *; grind

end Talmud.PinehasOffice
