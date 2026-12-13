import VerifiedTalmud.Catalog

namespace Talmud.TailorThread
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:11:1–2.
MODELING: Compare the doubled lengths in the school explanations of Ḥiyya and Bar Kappara. Treat the two reference lengths as parameters. No physical relation between needle length and pull length is supplied. -/

def owed (p : Person) (needle pull left : Nat) :=
  (p = «rabbi-chiyya» ∧ 2*needle ≤ left) ∨ (p = «bar-kappara» ∧ 2*pull ≤ left)

theorem difference (n x l : Nat) :
    (owed «rabbi-chiyya» n x l ∧ ¬ owed «bar-kappara» n x l) ↔
      2*n ≤ l ∧ l < 2*x := by
  have ne : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  simp [owed,ne,Ne.symm ne]

theorem same (n x : Nat) :
    (∀ l, owed «rabbi-chiyya» n x l ↔ owed «bar-kappara» n x l) ↔ n=x := by
  have ne : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  simp [owed,ne,Ne.symm ne]
  constructor
  · intro h
    have a := (h (2*n)).mp (Nat.le_refl _)
    have b := (h (2*x)).mpr (Nat.le_refl _)
    omega
  · rintro rfl l
    exact Iff.rfl

theorem firstWitness (n x : Nat) (h : n < x) :
    owed «rabbi-chiyya» n x (2*n) ∧ ¬ owed «bar-kappara» n x (2*n) := by
  rw [difference]
  omega

end Talmud.TailorThread
