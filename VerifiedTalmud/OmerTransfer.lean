import VerifiedTalmud.Catalog
/-! 70b:12–15. REVISION The proposed controversy on reaping is relocated to rooting. The named temporal cutoffs are also exchanged. Use an ordered time coordinate on which reaping precedes bringing. -/
namespace Talmud.OmerTransfer
open Catalog

inductive Reading where | initial | revised deriving DecidableEq
def cutoff (r : Reading) (p : Person) (harvest offering : Nat) :=
  if (r = .initial ↔ p = «rabbi-yonah») then harvest else offering

theorem exchange (a b : Nat) :
    cutoff .initial «rabbi-yonah» a b = cutoff .revised «rabbi-yose-b-zevida» a b ∧
    cutoff .initial «rabbi-yose-b-zevida» a b = cutoff .revised «rabbi-yonah» a b := by
  have ne : «rabbi-yose-b-zevida» ≠ «rabbi-yonah» := by decide
  simp [cutoff,ne]

theorem interval (h o t : Nat) :
    (t < cutoff .revised «rabbi-yonah» h o ∧ ¬t < cutoff .revised «rabbi-yose-b-zevida» h o) ↔
      h ≤ t ∧ t < o := by
  have ne : «rabbi-yose-b-zevida» ≠ «rabbi-yonah» := by decide
  simp [cutoff,ne]
  omega

theorem observable (h o : Nat) :
    (∃ t, t < cutoff .revised «rabbi-yonah» h o ∧ ¬ t < cutoff .revised «rabbi-yose-b-zevida» h o) ↔ h < o := by
  simp only [interval]
  constructor
  · rintro ⟨t,a,b⟩; omega
  · intro k; exact ⟨h,Nat.le_refl h,k⟩

end Talmud.OmerTransfer
