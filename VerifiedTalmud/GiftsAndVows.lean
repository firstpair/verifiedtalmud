import VerifiedTalmud.Catalog

namespace Talmud.GiftsAndVows
open Catalog
set_option autoImplicit false

/- Compare two paired profiles for the minor in this discussion.
   Dedication concerns only the voluntary offerings named here. -/
def profile (speaker : Person) (heave dedicate : Prop) :=
  (speaker = «rabbi-yehudah-b-ilai» ∧ heave ∧ ¬dedicate) ∨
  (speaker = «rabbi-yochanan-b-napacha» ∧ ¬heave ∧ dedicate)

theorem no_order (t d u v : Prop) (h : profile «rabbi-yehudah-b-ilai» t d) (k : profile «rabbi-yochanan-b-napacha» u v) :
    ¬(t → d) ∧ ¬(v → u) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold profile at *
  grind

theorem same_total (t d u v : Bool)
    (h : profile «rabbi-yehudah-b-ilai» (t=true) (d=true)) (k : profile «rabbi-yochanan-b-napacha» (u=true) (v=true)) :
    t.toNat + d.toNat = u.toNat + v.toNat ∧ t≠u ∧ d≠v := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold profile at *
  grind

end Talmud.GiftsAndVows
