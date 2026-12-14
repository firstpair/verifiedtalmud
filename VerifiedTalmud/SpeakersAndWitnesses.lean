import VerifiedTalmud.Catalog

namespace Talmud.SpeakersAndWitnesses
open Catalog

/- SOURCE: Sanhedrin 9b:2.
MODELING: In the proposed comparison under Yosei, abstract the issue as overlap of two sets. Two witnesses must themselves have spoken. Count distinct persons only. No sufficient condition for judgment is implied. -/

def test (p : Person) (witnesses : Nat) (overlap : Nat) := p=«rabbi-yose-b-chalafta» ∧ witnesses=2 ∧ overlap=witnesses

def possible (witnesses : Nat) (overlap : Nat) (speakers : Nat) := overlap≤witnesses ∧ overlap≤speakers

theorem minimumCount (witnesses : Nat) (overlap : Nat) (speakers : Nat) : possible witnesses overlap speakers → test «rabbi-yose-b-chalafta» witnesses overlap → 2≤speakers ∧ speakers-overlap=speakers-2 := by
  unfold test possible at *
  grind

theorem numberAlone (speakers : Nat) : 2≤speakers → possible 2 2 speakers ∧ possible 2 0 speakers ∧ test «rabbi-yose-b-chalafta» 2 2 ∧ ¬test «rabbi-yose-b-chalafta» 2 0 := by
  unfold test possible at *
  grind

end Talmud.SpeakersAndWitnesses
