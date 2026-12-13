import VerifiedTalmud.Catalog

namespace Talmud.FiveSourcesOneLapse
open Catalog

/- SOURCE: Keritot 15b:11.
MODELING: Use Shimon's version of Akiva's question about leftovers from five offerings. Keep both answers live, counting additional liabilities beyond the first. -/

def question (p : Person) (count : Nat) (extra : Nat) (separate : Prop) := p=«shimon-bar-yochai» ∧ ((separate ∧ count=5) ∨ (¬separate ∧ count=1)) ∧ count=extra+1

theorem noIntermediateLiability (count : Nat) (extra : Nat) (separate : Prop) : question «shimon-bar-yochai» count extra separate → (extra=0 ∨ extra=4) ∧ ¬(1<count ∧ count<5) := by
  unfold question at *
  grind

theorem resolvingTheQuestionByAPartialCount (count : Nat) (extra : Nat) (separate : Prop) : question «shimon-bar-yochai» count extra separate → 0<extra → separate ∧ extra=4 := by
  unfold question at *
  grind

end Talmud.FiveSourcesOneLapse
