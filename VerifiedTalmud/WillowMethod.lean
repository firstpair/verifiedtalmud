import VerifiedTalmud.Catalog

namespace Talmud.WillowMethod
open Catalog

/- SOURCE: Sukkah 43b:9.
MODELING: Track Abaye’s suggested extension from shared counts to a shared manner of observance. Model the reply as withholding the additional method constraint. -/

def evidence (p : Person) (n : Nat) := p=abaye ∧ (n=6 ∨ n=7)
def inferred (p : Person) (n : Nat) (take : Prop) := evidence p n ∧ take

theorem counter (n : Nat) (h : evidence abaye n) : evidence abaye n ∧ ¬inferred abaye n False := by
  exact ⟨h,fun k => k.2⟩

theorem test (n : Nat) (t : Prop) : evidence abaye n ∧ ¬inferred abaye n t ↔ (n=6 ∨ n=7) ∧ ¬t := by
  unfold inferred evidence at *
  grind

end Talmud.WillowMethod
