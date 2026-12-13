import VerifiedTalmud.Catalog

namespace Talmud.TrellisSurplus
open Catalog
set_option autoImplicit false

/- Compare the passage's small positive addition with the general
   handbreadth convention. base stands for eight cubits in these units. -/
def qualifies (p : Person) (base hand gap : Nat) :=
  (p = «rav-zera» ∧ base < gap) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ base+hand ≤ gap)

theorem disputed (b h g : Nat) :
    (qualifies «rav-zera» b h g ∧ ¬qualifies «rabbi-yochanan-b-napacha» b h g)
      ↔ b < g ∧ g < b+h := by
  have ne : «rav-zera» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [qualifies,ne,Ne.symm ne]

theorem resolution (b h : Nat) :
    (∃ g, qualifies «rav-zera» b h g ∧ ¬qualifies «rabbi-yochanan-b-napacha» b h g)
      ↔ 2 ≤ h := by
  simp only [disputed]
  constructor
  · rintro ⟨g,a,c⟩
    omega
  · exact fun hh => ⟨b+1,by omega,by omega⟩

end Talmud.TrellisSurplus
