import VerifiedTalmud.Catalog

namespace Talmud.CitySwap
open Catalog
set_option autoImplicit false

inductive Label | babel | bursif
  deriving DecidableEq

def render (p : Person) (later : Bool) (x : Label) :=
  if p = «rebbi-abba-b-joseph» ∧ later = true then
    match x with
    | .babel => Label.bursif
    | .bursif => Label.babel
  else x

theorem compare (x y : Label) (a b : Bool) :
    render «rebbi-abba-b-joseph» a x = render «rebbi-abba-b-joseph» b y ↔
       (a=b ↔ x=y) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem era_needed (decode : Label → Label) :
    ¬∀ a x, decode (render «rebbi-abba-b-joseph» a x) = x := by
  intro h
  have a := h true .babel
  have b := h false .bursif
  simp [render] at a b
  grind

end Talmud.CitySwap
