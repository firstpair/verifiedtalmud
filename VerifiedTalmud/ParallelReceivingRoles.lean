import VerifiedTalmud.Catalog

namespace Talmud.ParallelReceivingRoles
open Catalog

/- SOURCE: Menachot 53b:3–4.
MODELING: The two homilies identify the receiver as Moses, the object as Torah, the source as God and the beneficiaries as Israel. Use distinct role codes zero through three to test how far an interpretation by repeated words alone could succeed. -/

def goodRoles (p : Person) (goodM : Nat) (goodT : Nat) (goodG : Nat) (goodI : Nat) := p=«moses» ∧ goodM=0 ∧ goodT=1 ∧ goodG=2 ∧ goodI=3

def thisRoles (p : Person) (thisM : Nat) (thisT : Nat) (thisG : Nat) (thisI : Nat) := p=«moses» ∧ thisM=0 ∧ thisT=1 ∧ thisG=2 ∧ thisI=3

theorem wordAloneIsInsufficient (goodM : Nat) (goodT : Nat) (goodG : Nat) (goodI : Nat) : goodRoles «moses» goodM goodT goodG goodI → ∀ k : Nat, (k=goodM ∨ k=goodT) → k≠goodG ∧ k≠goodI := by
  unfold goodRoles at *
  grind

theorem rolePreservesReference (goodM : Nat) (goodT : Nat) (goodG : Nat) (goodI : Nat) (thisM : Nat) (thisT : Nat) (thisG : Nat) (thisI : Nat) : goodRoles «moses» goodM goodT goodG goodI → thisRoles «moses» thisM thisT thisG thisI → goodM=thisM ∧ goodT=thisT ∧ goodG=thisG ∧ goodI=thisI ∧ thisM≠thisG := by
  unfold goodRoles thisRoles at *
  grind

end Talmud.ParallelReceivingRoles
