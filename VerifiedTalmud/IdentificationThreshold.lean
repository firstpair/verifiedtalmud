import VerifiedTalmud.Catalog

namespace Talmud.IdentificationThreshold
open Catalog

/- SOURCE: Chullin 96a:3.
MODELING: Encode the two-witness comparison by evidential strengths on a common ordinal scale with an inclusive threshold. No real evidential weights are assumed. -/

def test (p : Person) (marks : Nat) (recognition : Nat) (threshold : Nat) := p=«rav-yitzhak-b-rav-mesharshiyya» ∧ marks<threshold ∧ threshold≤recognition

theorem minimumGap (marks : Nat) (recognition : Nat) (threshold : Nat) : test «rav-yitzhak-b-rav-mesharshiyya» marks recognition threshold → marks+1≤recognition := by
  unfold test at *
  grind

theorem uniqueThreshold (marks : Nat) (recognition : Nat) (threshold : Nat) : test «rav-yitzhak-b-rav-mesharshiyya» marks recognition threshold → ((∀ n : Nat, test «rav-yitzhak-b-rav-mesharshiyya» marks recognition n → n=threshold) ↔ recognition=marks+1) := by
  unfold test
  intro h
  constructor
  · intro g; have k := g (marks+1) (by grind); have j := g recognition (by grind); grind
  · grind

end Talmud.IdentificationThreshold
