import VerifiedTalmud.Catalog

namespace Talmud.GiftOnRecovery
open Catalog
set_option autoImplicit false

/- The replacement of one document by another is distinct from
   personal revocation on recovery. -/
def joint (a b : Person) (will gift : Prop) :=
  a = «rabbi-yochanan-b-napacha» ∧ b = «rabbi-shimon-b-lakish» ∧ (will → gift)

theorem exclusion (w g : Prop) (h : joint «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» w g)
    (finalGift : ¬g) : ¬w := fun yes => finalGift (h.2.2 yes)

theorem converse_open :
    ∃ w g, joint «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» w g ∧ g ∧ ¬w :=
  ⟨False,True,⟨rfl,rfl,fun _ => trivial⟩,trivial,id⟩

theorem independent_mechanisms (replaces : Prop) :
    ∃ w g, joint «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» w g ∧
      w ∧ g ∧ (¬replaces → ¬(g → replaces)) :=
  ⟨True,True,⟨rfl,rfl,id⟩,trivial,trivial,fun h f => h (f trivial)⟩

end Talmud.GiftOnRecovery
