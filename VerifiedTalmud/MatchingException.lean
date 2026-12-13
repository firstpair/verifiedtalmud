import VerifiedTalmud.FringeFibers
import VerifiedTalmud.Catalog

namespace Talmud.MatchingException
open Catalog
set_option autoImplicit false

abbrev fits := FringeFibers.fit

theorem transfer (w l a b : Prop) (x : fits «rava» w l a) (h : ¬fits «rava» w l b) : a ∧ ¬b ∧ ¬w ∧ ¬l := by
  unfold fits FringeFibers.fit at *
  grind

theorem replacement (w l : Prop) : (∀ s, fits «rava» w l s) ↔ w ∨ l := by
  constructor
  · intro h
    exact (FringeFibers.universal w l).mp ⟨h True,h False⟩
  · intro h s
    unfold fits FringeFibers.fit
    grind

end Talmud.MatchingException
