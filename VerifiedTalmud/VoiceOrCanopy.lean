import VerifiedTalmud.Catalog

namespace Talmud.VoiceOrCanopy
open Catalog

/- SOURCE: Sotah 12b:9.
MODELING: Two accounts of child and lad. Take Nehemiah's objection to the voice account as conditional on treating an older voice in infancy as a blemish. This tests readings of the passage only. -/

def voiceReading (p : Person) (infant : Prop) (voice : Prop) := p=«rabbi-yehudah-b-ilai» ∧ infant ∧ voice

def canopyReading (p : Person) (infant : Prop) (canopy : Prop) := p=«rabbi-nehemiyah» ∧ infant ∧ canopy

def objection (infant : Prop) (voice : Prop) (blemish : Prop) := infant ∧ voice → blemish

theorem underTheObjection (infant : Prop) (voice : Prop) (canopy : Prop) (blemish : Prop) : objection infant voice blemish → ¬blemish → (voiceReading «rabbi-yehudah-b-ilai» infant voice ∨ canopyReading «rabbi-nehemiyah» infant canopy) → canopyReading «rabbi-nehemiyah» infant canopy ∧ ¬voiceReading «rabbi-yehudah-b-ilai» infant voice := by
  unfold voiceReading canopyReading objection at *
  grind

theorem dependenceOnTheObjection  : voiceReading «rabbi-yehudah-b-ilai» True True ∧ canopyReading «rabbi-nehemiyah» True True ∧ ¬objection True True False := by
  unfold voiceReading canopyReading objection at *
  grind

end Talmud.VoiceOrCanopy
