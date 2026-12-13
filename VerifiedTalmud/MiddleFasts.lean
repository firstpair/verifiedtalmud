import VerifiedTalmud.Catalog

namespace Talmud.MiddleFasts
open Catalog

/- SOURCE: Taanit 14a:5–6.
MODELING: Number the three rounds 0, 1, 2. Keep the final report about the two outer rounds. For each earlier report allow any ordered pair of distinct rounds as its first and last. Test Ashi’s reconciliation without assuming which pair each speaker meant. -/

def fit (p : Person) (fast : Nat → Prop) (a b c d : Nat) :=
  p=«rav-ashi» ∧ a<b ∧ b≤2 ∧ c<d ∧ d≤2 ∧
  fast a ∧ ¬fast b ∧ ¬fast c ∧ fast d ∧ ¬fast 0 ∧ ¬fast 2

theorem ordered (f : Nat → Prop) (a b c d : Nat) (h : fit «rav-ashi» f a b c d) : a=1 ∧ b=2 ∧ c=0 ∧ d=1 := by
  unfold fit at h
  have x : a≠0 := by grind
  have y : d≠2 := by grind
  omega

theorem middle (f : Nat → Prop) : (∃ a b c d, fit «rav-ashi» f a b c d) ↔ ¬f 0 ∧ f 1 ∧ ¬f 2 := by
  constructor
  · rintro ⟨a,b,c,d,h⟩; have k := ordered f a b c d h; unfold fit at h; grind
  · intro h; exact ⟨1,2,0,1,by unfold fit; grind⟩

end Talmud.MiddleFasts
