import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PausesInRefusal
open Catalog

/- SOURCE: Yevamot 106b:6–9.
MODELING: Compare Abaye's continuous prompting for both with Kahana's qualification of Rava's permissive view. Score only the pauses. -/

def strictRule (p : Person) (herPause : Prop) (hisPause : Prop) := p=abaye ∧ ¬herPause ∧ ¬hisPause

def qualified (p : Person) (herPause : Prop) := p=rava ∧ ¬herPause

def attribution8 : List String := ["רב", "אשי", "אשכחיה", "לרב", "כהנא", "דקמצטער", "ומקרי", "לה", "לא", "אבה", "יבמי", "אמר", "ליה", "לא", "סבר", "ליה", "מר", "להא", "דרבא"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution8.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution8.drop 3).take 2 = ["לרב", "כהנא"]) else
  false

theorem newlyToleratedPause (herPause : Prop) (hisPause : Prop) : (participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    (qualified rava herPause ∧ ¬strictRule abaye herPause hisPause ↔ ¬herPause ∧ hisPause) := by
  refine ⟨by decide, ?_⟩
  unfold strictRule qualified at *
  grind

theorem whyTheCorrectionMatters (herPause : Prop) : (participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    (herPause → ¬qualified rava herPause ∧ ¬strictRule abaye herPause False) := by
  refine ⟨by decide, ?_⟩
  unfold strictRule qualified at *
  grind

end Talmud.PausesInRefusal
