import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 59b:11. Zeira infers a city's former status from Hiyya bar Asi's practice. Abaye supplies a different explanation at 59b:12.
MODEL: Only two candidate permissions for one citywide eruv.
-/
namespace Talmud.BlockedGate
open Catalog

def consistent (actor : Person) (privateOrigin obstruction : Prop) :=
  actor = «rav-hiyya-b-asi» ∧ (privateOrigin ∨ obstruction)

theorem identifies (b : Prop) :
    (∀ p, consistent «rav-hiyya-b-asi» p b → p) ↔ ¬ b := by
  constructor
  · intro h hb; exact h False ⟨rfl, Or.inr hb⟩
  · intro h p hp; exact hp.2.resolve_right h

theorem change (p b : Prop) :
    (consistent «rav-hiyya-b-asi» p b ∧ ¬ consistent «rav-hiyya-b-asi» p False) ↔
      b ∧ ¬ p := by
  simp [consistent]
  grind

end Talmud.BlockedGate
