import VerifiedTalmud.Catalog
/-! Nazir 65a:5. SOURCE: Yeshevav proposes counting two known and one
newly discovered grave. Akiva requires a triple with uniform prior status.
MODEL: exactly three graves. Other spatial and burial criteria are held fixed. -/
namespace Talmud.MixedGraves
open Catalog

def counts (p : Person) (known fresh : Nat) :=
  known + fresh = 3 ∧ ((p = «rabbi-akiva» ∧ (known = 3 ∨ fresh = 3)) ∨
    (p = «rabbi-yeshevav» ∧ known = 2 ∧ fresh = 1))

theorem endpoints (a b : Nat) : counts «rabbi-akiva» a b ↔
    ((a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)) := by
  have ne : «rabbi-akiva» ≠ «rabbi-yeshevav» := by decide
  simp [counts,ne]
  omega

theorem bothKinds (a b : Nat) (h : a+b = 3) :
    ¬counts «rabbi-akiva» a b ↔ 0 < a ∧ 0 < b := by
  rw [endpoints]
  omega

theorem proposed : counts «rabbi-yeshevav» 2 1 ∧ ¬counts «rabbi-akiva» 2 1 := by
  rw [endpoints]
  exact ⟨⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩, by decide⟩

theorem equalTotals : 2+1 = (3+0 : Nat) ∧ counts «rabbi-akiva» 3 0 ∧ ¬counts «rabbi-akiva» 2 1 := by
  simp [endpoints]

theorem reversal (a b : Nat) : counts «rabbi-akiva» a b ↔ counts «rabbi-akiva» b a := by
  rw [endpoints,endpoints]
  omega

end Talmud.MixedGraves
