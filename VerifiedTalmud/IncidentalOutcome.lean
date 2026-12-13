import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 22:6:1. The mishna permits ordinary washing even with incidental recovery.
MODEL: Distinguish ordinary conduct from the excluded special treatment. Count ordinary episodes by outcome, making no claim about efficacy.
-/
namespace Talmud.IncidentalOutcome
open Catalog

def permitted (ordinaryRecovered ordinaryOther special total allowed : Nat) := allowed=ordinaryRecovered+ordinaryOther ∧ total=allowed+special

theorem criterion (r o s t a : Nat) (h : permitted r o s t a) :
    t-a=s ∧ (a>o ↔ r>0) := by
  simp [permitted] at * <;> grind

theorem boundary (r o s t a : Nat) (k : Nat) (h : permitted r o s t a) :
    permitted (r+k) (o-k) s t a ↔ k≤o := by
  simp [permitted] at * <;> grind

end Talmud.IncidentalOutcome
