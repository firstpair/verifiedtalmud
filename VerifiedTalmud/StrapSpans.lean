import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 35b:5. Rami reports a finger measure. Rav Ashi demonstrates a straight span in contrast to the bowed one.
MODEL: Parameterize both lengths without assuming an anatomical conversion.
-/
namespace Talmud.StrapSpans
open Catalog

def fits (v : Person) (b s n : Nat) :=
  (if v=«rav-ashi» then s else b)≤n

theorem agreement (b s n : Nat) :
    (fits «rav-ashi» b s n ↔ b≤n) ↔ n<min b s ∨ max b s≤n := by
  simp [fits]; omega

theorem distinguishable (b s : Nat) :
    (∀ n, fits «rav-ashi» b s n ↔ b≤n) ↔ b=s := by
  simp [fits]
  constructor
  · intro h; have a := h b; have c := h s; omega
  · intro h; subst b; simp

end Talmud.StrapSpans
