import VerifiedTalmud.Catalog

namespace Talmud.PersonalCubits
open Catalog

/- SOURCE: Eruvin 48a:16–19.
MODELING: Pappa’s answer uses personal cubits except for disproportionate limbs. Following the English, substitute a standard cubit in that exception. Og is Mesharshiya’s hypothetical example. No actual dimensions are assigned. -/

def grantFor (p : Person) (exceptional : Prop) (own standard length : Nat) :=
  p = «rav-pappa» ∧ ((exceptional ∧ length = 4*standard) ∨ (¬ exceptional ∧ length = 4*own))

theorem standardCase (e : Prop) (o s : Nat) :
    grantFor «rav-pappa» e o s (4*s) ↔ e ∨ o = s := by
  by_cases h : e <;> simp [grantFor,h,eq_comm] <;> omega

theorem recover {e : Prop} {o s l : Nat} (h : grantFor «rav-pappa» e o s l)
    (ne : o ≠ s) : l = 4*s ↔ e := by
  unfold grantFor at h
  by_cases t : e <;> simp [t] at * <;> omega

def objection (asker subject : Person) (need own standard : Nat) :=
  asker = «rav-mesharshiya» ∧ subject = «og» ∧ 4*standard < need ∧ need ≤ 4*own

theorem ogRange (o s : Nat) :
    (∃ n, objection «rav-mesharshiya» «og» n o s) ↔ s < o := by
  constructor
  · rintro ⟨n,_,_,h⟩
    omega
  · exact fun h => ⟨4*o,rfl,rfl,by omega⟩

theorem exception (o s : Nat) (h : o < s) :
    grantFor «rav-pappa» True o s (4*s) ∧ ¬ grantFor «rav-pappa» False o s (4*s) := by
  rw [standardCase,standardCase]
  simp [Nat.ne_of_lt h]

end Talmud.PersonalCubits
