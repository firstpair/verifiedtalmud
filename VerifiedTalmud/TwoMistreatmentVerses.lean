import VerifiedTalmud.Catalog

namespace Talmud.TwoMistreatmentVerses
open Catalog

/- SOURCE: Bava Metzia 58b:6–8.
MODELING: Reconstruct the derivation by assuming the later verse has one of two senses and does not merely repeat the earlier financial rule. Test that nonredundancy assumption separately. -/

def alternatives (secondFinancial : Prop) (secondSpeech : Prop) := secondFinancial ∨ secondSpeech

def freshSense (financialCovered : Prop) (secondFinancial : Prop) := financialCovered → ¬secondFinancial

theorem whySpeechFollows (financialCovered : Prop) (secondFinancial : Prop) (secondSpeech : Prop) : alternatives secondFinancial secondSpeech → freshSense financialCovered secondFinancial → financialCovered → secondSpeech ∧ ¬secondFinancial := by
  unfold alternatives freshSense at *
  grind

theorem costOfRejectingSpeech (financialCovered : Prop) (secondFinancial : Prop) (secondSpeech : Prop) : alternatives secondFinancial secondSpeech → financialCovered → ¬secondSpeech → secondFinancial ∧ ¬freshSense financialCovered secondFinancial := by
  unfold alternatives freshSense at *
  grind

end Talmud.TwoMistreatmentVerses
