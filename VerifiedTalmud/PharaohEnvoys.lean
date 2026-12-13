import VerifiedTalmud.Catalog
/-! 94b:2. SOURCE the two narrative comparisons. Restrict correspondence to the proposed pairing of direct and mediated acts. -/
namespace Talmud.PharaohEnvoys
open Catalog

def parallel (king : Person) (challenge response : Prop) :=
  ((king = «pharaoh» ∧ ¬ challenge) ∨ (king = «sennacherib» ∧ challenge)) ∧ (response ↔ challenge)

theorem inferKing (k : Person) (a b : Prop) (h : parallel k a b) :
    (k = «pharaoh» ↔ ¬ b) ∧ (k = «sennacherib» ↔ b) := by
  have n : «pharaoh» ≠ «sennacherib» := by decide
  unfold parallel at h
  grind

theorem switch (a b : Prop) : parallel «pharaoh» a b ↔ parallel «sennacherib» (¬ a) (¬ b) := by
  have n : «pharaoh» ≠ «sennacherib» := by decide
  simp [parallel,n,Ne.symm n]
  grind

end Talmud.PharaohEnvoys
