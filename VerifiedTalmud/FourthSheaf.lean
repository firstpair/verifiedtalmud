import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 6:3:3. Bun bar Hiyya (Avin in the English) distinguishes the two reports by whether a sixth sheaf remains.
MODEL: The first three have been taken and the fourth forgotten. Test removal of the fifth versus the lapse of enough time to take it. Completion implies sufficient elapsed time.
-/
namespace Talmud.FourthSheaf
open Catalog

def forgotten (v : Person) (sixth removed elapsed : Prop) :=
  v = «rebbi-abun-b-rebbi-hiyya» ∧ ((sixth ∧ removed) ∨ (¬ sixth ∧ elapsed))

theorem diagnostic (r e : Prop) :
    (forgotten «rebbi-abun-b-rebbi-hiyya» False r e ∧
    ¬ forgotten «rebbi-abun-b-rebbi-hiyya» True r e) ↔ e ∧ ¬ r := by
  simp [forgotten]

theorem inference (s r e : Prop) :
    (forgotten «rebbi-abun-b-rebbi-hiyya» s r e ∧ ¬ r) ↔ ¬ s ∧ e ∧ ¬r := by
  simp [forgotten]
  grind

theorem necessaryTime (s r e : Prop) (h : r → e)
    (k : forgotten «rebbi-abun-b-rebbi-hiyya» s r e) : e := by
  unfold forgotten at k
  grind

theorem timingAlone (rule : Prop → Prop) :
    ¬ (∀ s : Prop, rule True ↔ forgotten «rebbi-abun-b-rebbi-hiyya» s False True) := by
  intro h
  have a := h True
  have b := h False
  simp [forgotten] at a b
  contradiction

end Talmud.FourthSheaf
