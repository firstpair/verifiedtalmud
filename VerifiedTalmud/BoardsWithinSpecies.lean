import VerifiedTalmud.Catalog

namespace Talmud.BoardsWithinSpecies
open Catalog
set_option autoImplicit false

def inference (p : Person) (b r t w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b → r) ∧ (r → t) ∧ (w → ¬r))

theorem boards (b r t w : Prop) (h : inference «rabbi-yehudah-b-ilai» b r t w) (k : b) : t ∧ r ∧ ¬w := by
  unfold inference at *
  grind

theorem walls (r t w : Prop) (h : inference «rabbi-yehudah-b-ilai» True r t w) (o : Prop) (k : o → w) : ¬o ∧ ¬w := by
  unfold inference at *
  grind

end Talmud.BoardsWithinSpecies
