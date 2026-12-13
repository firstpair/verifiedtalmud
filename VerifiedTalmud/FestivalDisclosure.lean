import VerifiedTalmud.Catalog

namespace Talmud.FestivalDisclosure
open Catalog
set_option autoImplicit false

def occasion (p : Person) (four galilee eve : Prop) :=
  four ∨ (p = «rabbi-yose-hagelili» ∧ galilee ∧ eve)
def notify (p : Person) (interval wedding : Prop) :=
  ¬interval ∨ (p = «rabbi-yehudah-b-ilai» ∧ wedding)

theorem regional (f g e : Prop) :
    (occasion «rabbi-yose-hagelili» f g e ∧ ¬f) ↔ g ∧ e ∧ ¬f := by
  unfold occasion
  grind

theorem intervalTest (w : Prop) :
    (notify «rabbi-yehudah-b-ilai» True w ↔ notify «rabbi-yehudah-b-ilai» False w) ↔ w := by
  simp [notify]

end Talmud.FestivalDisclosure
