import VerifiedTalmud.Catalog
/-! Pesachim 119a:8–10. SOURCE: chains of transfer. MODEL: only the
uninterrupted opening three links and the two links through Sennacherib.
No link inferred from mere succession or continued storage. -/
namespace Talmud.TreasureRoute
open Catalog

def transfer (p q : Person) := (p,q) ∈
  [(«rehoboam»,«shisak»),(«shisak»,«zerah-king-of-kush»),(«zerah-king-of-kush»,«asa»),(«ahaz»,«sennacherib»),(«sennacherib»,«hezekiah»)]

theorem middle (p : Person) :
    (transfer «rehoboam» p ∧ transfer p «zerah-king-of-kush») ↔ p = «shisak» := by
  constructor
  · rintro ⟨h,_⟩
    simp [transfer] at h
    rcases h with ⟨he,rfl⟩|⟨he,rfl⟩|⟨he,rfl⟩|⟨he,rfl⟩|⟨he,rfl⟩ <;> first | rfl | revert he; decide
  · rintro rfl
    unfold transfer
    decide

theorem twoSteps : transfer «shisak» «zerah-king-of-kush» ∧ transfer «zerah-king-of-kush» «asa» ∧ ¬transfer «shisak» «asa» := by
  unfold transfer
  decide

theorem notTransitive : ¬∀ p q r, transfer p q → transfer q r → transfer p r :=
  fun h => twoSteps.2.2 (h _ _ _ twoSteps.1 twoSteps.2.1)

theorem recovery : transfer «ahaz» «sennacherib» ∧ transfer «sennacherib» «hezekiah» ∧ ¬transfer «ahaz» «hezekiah» := by
  unfold transfer
  decide

end Talmud.TreasureRoute
