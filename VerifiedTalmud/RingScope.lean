import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 52b:10-13. The Gemara narrows Rabbi Eliezer’s ring comparison to wholly metallic human finger rings. Mixed rings follow the main ring.
MODEL: Track the narrowed comparison separately from susceptibility in the stated metal and coral examples.
-/
namespace Talmud.RingScope
open Catalog

def scope (v : Person) (finger body signet : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ finger ∧ body ∧ signet
def liable (finger body _signet : Prop) := finger ∧ body

theorem excess (f b s : Prop) :
    (liable f b s ∧ ¬scope «rabbi-eliezer-b-hyrcanus» f b s) ↔ f ∧ b ∧ ¬s := by
  simp [scope,liable] at * <;> grind

theorem swap (f b s : Prop) (h : scope «rabbi-eliezer-b-hyrcanus» f b s) :
    liable f s b ∧ liable f b s := by
  simp [scope,liable] at * <;> grind

end Talmud.RingScope
