import VerifiedTalmud.Catalog

namespace Talmud.PassingAnimals
open Catalog
set_option autoImplicit false

/- Walking against recumbent, recumbent against walking, both walking. -/
def charged (authority : Person) (wr rw ww : Nat) :=
  if authority = «rabbi-shimon-b-lakish» then rw + ww else wr + rw + ww

theorem difference (a b c : Nat) :
    charged «rabbi-yochanan-b-napacha» a b c = a + charged «rabbi-shimon-b-lakish» a b c := by
  simp [charged,show «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» by decide]
  omega

theorem reversal (a b c : Nat) :
    charged «rabbi-shimon-b-lakish» a b c = charged «rabbi-shimon-b-lakish» b a c ↔ a = b := by
  simp [charged]
  omega

end Talmud.PassingAnimals
