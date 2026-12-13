import VerifiedTalmud.Catalog

namespace Talmud.ShuttleValue
open Catalog
set_option autoImplicit false

def remedy (p : Person) (benefit removed : Nat) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ benefit = removed

theorem combine (a b x y : Nat) (h : remedy «rabbi-eliezer-b-hyrcanus» a x) (k : remedy «rabbi-eliezer-b-hyrcanus» b y) : remedy «rabbi-eliezer-b-hyrcanus» (a+b) (x+y) := by
  unfold remedy at *
  grind

theorem converse (a b x y : Nat) (h : remedy «rabbi-eliezer-b-hyrcanus» (a+b) (x+y)) :
    remedy «rabbi-eliezer-b-hyrcanus» a x ↔ remedy «rabbi-eliezer-b-hyrcanus» b y := by
  unfold remedy at *
  grind

end Talmud.ShuttleValue
