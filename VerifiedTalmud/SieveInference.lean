import VerifiedTalmud.Catalog

namespace Talmud.SieveInference
open Catalog
set_option autoImplicit false

def alternative (p : Person) (stated forbiddenUse innocentUse : Prop) :=
  p = «rav-zera» ∧ ¬stated ∧ forbiddenUse ∧ innocentUse

theorem ambiguity (s f i : Prop) :
    alternative «rav-zera» s f i → ¬ (f → ¬i) ∧ ¬s := by
  unfold alternative
  grind

theorem evidence (s f i : Prop) (implicit : ¬s) (risk : f) :
    (¬alternative «rav-zera» s f i) ↔ ¬i := by
  unfold alternative
  grind

/- Ask whether a negative utterance can serve as a prohibition
   for the local group. Separate the two possible referents. -/
def reading (reader : Person) (localBan otherBan normative : Prop) :=
  (reader = «rebbi-hananiah-b-pappus» ∧ (normative → localBan)) ∨
  (reader = «rabbi-shmuel-b-nahmani» ∧ (normative → otherBan))

theorem local_objection (n : Prop) :
    (∀ b c, reading «rebbi-hananiah-b-pappus» b c n → b) ↔ n := by
  constructor
  · intro h
    exact h n False (.inl ⟨rfl,id⟩)
  · intro a b c h
    have distinct : «rebbi-hananiah-b-pappus» ≠ «rabbi-shmuel-b-nahmani» := by decide
    unfold reading at h
    grind

theorem reply (b n : Prop) :
    ∃ c, reading «rabbi-shmuel-b-nahmani» b c n ∧
      (reading «rebbi-hananiah-b-pappus» b c n ↔ (n → b)) := by
  refine ⟨True, .inr ⟨rfl, fun _ => trivial⟩, ?_⟩
  simp [reading,show «rebbi-hananiah-b-pappus» ≠ «rabbi-shmuel-b-nahmani» by decide]

end Talmud.SieveInference
