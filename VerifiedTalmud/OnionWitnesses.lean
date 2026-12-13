import VerifiedTalmud.Catalog
import VerifiedTalmud.OnionGrowth
/-! Nedarim 58a:5 and Jerusalem Sheviit 6:3:1. MODEL:
closed vocabulary for the conditional particles in the two local
Hebrew witnesses. Unrecognized or doubled negatives fail. Check
the resulting readings against both previously formalized tests. -/
namespace Talmud.OnionWitnesses
open Catalog

def bavli : List String := ["אם", "יכולין"]
def jerusalem : List String := ["אִם", "אֵינָן", "יְכוֹלִין"]

def polarity : List String → Option Bool
  | ["אם","יכולין"] => some true
  | ["אִם","אֵינָן","יְכוֹלִין"] => some false
  | _ => none

def cited (p : Person) (ws : List String) (pulls : Prop) :=
  p=«rabbi-hanina-b-antigonos» ∧ ((polarity ws = some true ∧ pulls) ∨ (polarity ws = some false ∧ ¬pulls))

theorem decode : polarity bavli=some true ∧ polarity jerusalem=some false := by decide

theorem positive (color pulls : Prop) :
    cited «rabbi-hanina-b-antigonos» bavli pulls ↔ OnionGrowth.indicated .pulling color pulls := by
  simp [cited,decode.1,OnionGrowth.indicated]

theorem negative (color pulls : Prop) :
    cited «rabbi-hanina-b-antigonos» jerusalem pulls ↔ OnionLeaves.indicated .pulling color pulls := by
  simp [cited,decode.2,OnionLeaves.indicated]

theorem opposite (p : Prop) :
    cited «rabbi-hanina-b-antigonos» bavli p ↔ ¬ cited «rabbi-hanina-b-antigonos» jerusalem p := by
  rw [positive True,negative True]
  simp [OnionLeaves.indicated,OnionGrowth.indicated]

theorem rejected (ws : List String) (h : polarity ws=none) (p : Prop) :
    ¬ cited «rabbi-hanina-b-antigonos» ws p ∧ ¬ cited «rabbi-hanina-b-antigonos» ws (¬p) := by
  simp [cited,h]

theorem characteristic (ws : List String) :
    (∀ p, cited «rabbi-hanina-b-antigonos» ws p ↔ cited «rabbi-hanina-b-antigonos» bavli p) ↔ polarity ws=some true := by
  constructor
  · intro h
    have := h True
    simp [cited,decode.1] at this
    exact this
  · intro h p
    simp [cited,decode.1,h]

end Talmud.OnionWitnesses
