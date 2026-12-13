import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDepth
open Catalog

/- SOURCE: Zevachim 55a:1–3.
MODELING: Abstract the objection to a second successive juxtaposition. Restrict to this principle in the cited sacred context. The register duplicates the patronymic of the initial speaker, so only Rava is indexed. -/

inductive Subject where | burnt | sin | communal
open Subject

def adjacent (s t : Subject) :=
  (s = burnt ∧ t = sin) ∨ (s = sin ∧ t = communal) ∨ (s = burnt ∧ t = communal)

def mayDerive (p : Person) (depth : Nat) (source target : Subject) :=
  p = rava ∧ depth = 0 ∧ adjacent source target

theorem noChain (s t u : Subject) (n : Nat)
    (first : mayDerive rava n s t) : ¬ mayDerive rava (n+1) t u := by
  have h := first.2.1
  simp [mayDerive,h]

theorem directOnly (s : Subject) (n : Nat) :
    (mayDerive rava n s communal ∧ s ≠ sin) ↔ n = 0 ∧ s = burnt := by
  cases s <;> simp [mayDerive,adjacent]

theorem graphInsufficient :
    adjacent burnt sin ∧ adjacent sin communal ∧ ¬ mayDerive rava 1 sin communal ∧
    mayDerive rava 0 burnt communal := by
  simp [mayDerive,adjacent]

end Talmud.AnalogyDepth
