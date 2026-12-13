import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 12a:4. A strip of Judah enters Benjamin’s region. The longing in §5 presupposes that location and assignment differ.
MODEL: Index positions within the larger region, marking membership of the strip. Use the biblical Benjamin.
-/
namespace Talmud.BenjaminStrip
open Catalog

def assigned (p : Person) (strip : Prop) :=
  (p=«judah» ∧ strip) ∨ (p=«benjamin» ∧ ¬strip)

theorem exclusive (s : Prop) :
    assigned «judah» s ↔ ¬assigned «benjamin» s := by
  simp [assigned,«judah»,«benjamin»]

theorem exception (s : Nat → Prop) :
    (∃ i, assigned «judah» (s i)) ↔ ¬∀ i, assigned «benjamin» (s i) := by
  simp [assigned,«judah»,«benjamin»]

theorem noLocationRule (f : Prop → Prop) :
    ¬∀ s : Prop, assigned «benjamin» s ↔ f True := by
  intro h
  have a := h True
  have b := h False
  simp [assigned,«judah»,«benjamin»] at a b
  contradiction

end Talmud.BenjaminStrip
