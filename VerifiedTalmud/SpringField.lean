import VerifiedTalmud.Catalog

namespace Talmud.SpringField
open Catalog
set_option autoImplicit false

/- Spring status is independent of the kind of field in the final
   explanation. Only the expressly noted extreme case is used for Meir. -/
def judgment (authority : Person) (allow : Bool → Bool → Prop) :=
  (authority = «rabbi-yehudah-b-ilai» ∧
    ∀ fresh dependent, allow fresh dependent ↔ dependent = true) ∨
  (authority = «rabbi-meir» ∧ allow true false)

theorem fixed_field (r : Bool → Bool → Prop)
    (h : judgment «rabbi-yehudah-b-ilai» r) (f : Bool) :
    r true f ↔ r false f := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have x := (h.resolve_right (fun a => d a.1)).2
  exact (x true f).trans (x false f).symm

theorem separating (r : Bool → Bool → Prop) (h : judgment «rabbi-meir» r) :
    ¬judgment «rabbi-yehudah-b-ilai» r := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  intro j
  have a := (h.resolve_left (fun a => d a.1.symm)).2
  exact Bool.noConfusion (((j.resolve_right (fun k => d k.1)).2 true false).mp a)

theorem extrapolate (r : Bool → Bool → Prop) (h : judgment «rabbi-meir» r)
    (easier : r true false → ∀ a b, r a b) : ∀ a b, r a b := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  exact easier (h.resolve_left (fun a => d a.1.symm)).2

end Talmud.SpringField
