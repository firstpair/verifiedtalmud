import VerifiedTalmud.Catalog
/-! 4:3:2. Keep both proposed starting points. Apply only the precedence condition drawn from Rabbi Ḥiyya’s teaching. -/
namespace Talmud.WitnessOfferingOrder
open Catalog

def follows (p : Person) (event gift : Nat) := p = «rabbi-chiyya» ∧ event < gift
theorem unresolved (oath denial gift : Nat) :
    (follows «rabbi-chiyya» oath gift ∧ ¬ follows «rabbi-chiyya» denial gift) ↔ oath < gift ∧ gift ≤ denial := by
  simp [follows]
theorem strictGap (oath denial : Nat) :
    (∃ g, follows «rabbi-chiyya» oath g ∧ g < denial ∧ ¬ follows «rabbi-chiyya» denial g) ↔ oath+1 < denial := by
  simp only [follows]
  constructor
  · rintro ⟨g,⟨_,h⟩,k,_⟩; omega
  · intro h; exact ⟨oath+1,⟨True.intro,by omega⟩,h,fun t => by have := t.2; omega⟩

end Talmud.WitnessOfferingOrder
