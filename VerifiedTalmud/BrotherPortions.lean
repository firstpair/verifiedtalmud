import VerifiedTalmud.EachNeighbor
import VerifiedTalmud.Catalog

namespace Talmud.BrotherPortions
open Catalog
set_option autoImplicit false

def separate (p : Person) (h o r : Prop) := p=«rav» ∧ h ∧ o ∧ ¬r

theorem exception (h o r : Prop) : ¬(separate «rav» h o r ↔ separate «rav» h (¬o) r) ↔ h ∧ ¬r := by
  unfold separate at *
  grind

theorem five (h o r : Prop) (n k : Nat) (x : separate «rav» h o r) (y : n+k≤4) : (EachNeighbor.waiver «rabbah-b-nachmani» (n+k) ∧ separate «rav» h o False) ↔ 4-n=k := by
  have a : separate «rav» h o False := ⟨rfl,x.2.1,x.2.2.1,not_false⟩
  exact (and_iff_left a).trans (EachNeighbor.complete n k y)

end Talmud.BrotherPortions
