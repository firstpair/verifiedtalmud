import VerifiedTalmud.Catalog
/-! 18a:2–4. Two proposed proof texts and two possible exceptions. Model availability of arguments, not the truth of an exception. Seir is a place in the first citation. -/
namespace Talmud.InheritanceObjections
open Catalog

def usable (p : Person) (special convertHonor : Prop) :=
  p = «esau» ∧ ¬special ∨ p = «lot» ∧ ¬convertHonor
def supports (e h : Prop) := ∃ p, usable p e h
theorem blocked (e h : Prop) : ¬supports e h ↔ e ∧ h := by
  classical
  constructor
  · intro f
    exact ⟨Classical.byContradiction (fun a => f ⟨«esau»,.inl ⟨rfl,a⟩⟩),
      Classical.byContradiction (fun a => f ⟨«lot»,.inr ⟨rfl,a⟩⟩)⟩
  · rintro ⟨a,b⟩ ⟨_,u⟩
    exact u.elim (fun x => x.2 a) (fun x => x.2 b)
theorem replacement (p : Person) (h : usable p True False) : p = «lot» :=
  h.elim (fun x => False.elim (x.2 trivial)) And.left
theorem challenge : usable «lot» True False ∧ ¬usable «lot» True True := by simp [usable]

end Talmud.InheritanceObjections
