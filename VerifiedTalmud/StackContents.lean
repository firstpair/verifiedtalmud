import VerifiedTalmud.Catalog

namespace Talmud.StackContents
open Catalog
set_option autoImplicit false

/- Fix a stack, disjoint valuations, and the qualification based
   on customary placement. The separate evidence issue is held aside. -/
def comparison (teacher reporter : Person) (grain tools other broad narrow : Nat) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ reporter = «rabbi-yochanan-b-napacha» ∧
  broad = grain + tools + other ∧ narrow = grain + tools

theorem gap (g t o a b : Nat)
    (h : comparison «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g t o a b) :
    a-b = o ∧ (a=b ↔ o=0) ∧ g ≤ b := by unfold comparison at h; omega

theorem recovery (g a b : Nat) :
    (∃ t o, comparison «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g t o a b)
    ↔ g ≤ b ∧ b ≤ a := by
  constructor
  · rintro ⟨t,o,h⟩
    unfold comparison at h
    omega
  · intro h
    exact ⟨b-g,a-b,rfl,rfl,by omega,by omega⟩

theorem tools_not_gap (g t a b : Nat)
    (h : comparison «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g t 0 a b)
    (ht : 0 < t) : g < a ∧ b = a := by unfold comparison at h; omega

end Talmud.StackContents
