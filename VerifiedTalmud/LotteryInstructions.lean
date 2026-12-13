import VerifiedTalmud.Catalog

namespace Talmud.LotteryInstructions
open Catalog

/- SOURCE: Yoma 39a:11–13.
MODELING: In Rabbi Yehuda's report of Rabbi Eliezer, the draw designates the speaker. Track the two exclusive locations of the specified lot and the resulting instructions. -/

def record (p : Person) (priestDraws : Prop) (deputyDraws : Prop) (deputySpeaks : Prop) (headSpeaks : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(priestDraws ↔ deputyDraws) ∧ (deputySpeaks ↔ priestDraws) ∧ (headSpeaks ↔ deputyDraws)

theorem oneInstruction (priestDraws : Prop) (deputyDraws : Prop) (deputySpeaks : Prop) (headSpeaks : Prop) : record «rabbi-yehudah-b-ilai» priestDraws deputyDraws deputySpeaks headSpeaks → ¬(deputySpeaks ↔ headSpeaks) := by
  unfold record at *
  grind

theorem recoveringTheDraw (priestDraws : Prop) (deputyDraws : Prop) (deputySpeaks : Prop) (headSpeaks : Prop) : record «rabbi-yehudah-b-ilai» priestDraws deputyDraws deputySpeaks headSpeaks → ¬deputySpeaks → headSpeaks ∧ deputyDraws ∧ ¬priestDraws := by
  unfold record at *
  grind

end Talmud.LotteryInstructions
