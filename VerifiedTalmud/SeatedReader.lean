import VerifiedTalmud.Catalog

namespace Talmud.SeatedReader
open Catalog
set_option autoImplicit false

/- Actual reading is distinguished from credited reading.
   Crediting a hearer is a specific bridge used by the argument. -/
def credited (reader : Person) (hears : Person → Prop) (x : Person) :=
  x = reader ∨ hears x

theorem distinct_hearer (king : Person) (hne : king ≠ «shafan») (hears : Person → Prop) :
    credited «shafan» hears king ↔ hears king := by simp [credited,hne]

theorem other_blesses (other : Person) (h : other ≠ «rabbi-meir»)
    (hears : Person → Prop) (hearsReader : hears other) :
    credited «rabbi-meir» hears other ∧
      ¬(∀ x, credited «rabbi-meir» hears x → x = «rabbi-meir») := by
  have hc : credited «rabbi-meir» hears other := .inr hearsReader
  exact ⟨hc,fun h' => h (h' other hc)⟩

theorem second_hand (x y : Person) (hx : x ≠ «shafan») (hne : y ≠ «shafan») (sep : y ≠ x) :
    ∃ H : Person → Person → Prop, credited «shafan» (H «shafan») x ∧
      credited x (H x) y ∧ ¬credited «shafan» (H «shafan») y := by
  refine ⟨fun a b => (a = «shafan» ∧ b = x) ∨ (a = x ∧ b = y),?_⟩
  simp [credited,hx,Ne.symm hx,hne,sep]

end Talmud.SeatedReader
