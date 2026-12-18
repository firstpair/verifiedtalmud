import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RestoredScript
open Catalog

/- SOURCE: Sanhedrin 22a:3–4.
MODELING: Rabbi’s account of Ashurit separates initial and restored use from an intervening disruption. No claim about an alternate script’s precise identity. -/

def restoration (p : Person) (initial : Prop) (middle : Prop) (finalUse : Prop) := p=rabi ∧ initial ∧ ¬middle ∧ finalUse

def attribution3 : List String := ["תניא", "רבי", "אומר", "בתחלה", "בכתב", "זה", "ניתנה", "תורה", "לישראל", "כיון", "שחטאו", "נהפך", "להן", "לרועץ", "כיון", "שחזרו", "בהן", "החזירו", "להם", "שנאמר", "(זכריה", "ט,", "יב)", "שובו", "לביצרון", "אסירי", "התקוה", "גם", "היום", "מגיד", "משנה", "אשיב", "לך"]

def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((attribution3.drop 20).take 1 = ["(זכריה"]) else
  false

theorem interruptedContinuity (initial : Prop) (middle : Prop) (finalUse : Prop) : (participant «zechariah» = true) ∧
    (initial → finalUse → (restoration rabi initial middle finalUse ↔ ¬(initial ∧ middle ∧ finalUse))) := by
  refine ⟨by decide, ?_⟩
  unfold restoration at *
  grind

theorem monotoneCounterexample (initial : Prop) (middle : Prop) (finalUse : Prop) : (participant «zechariah» = true) ∧
    (restoration rabi initial middle finalUse → ¬(initial → middle) ∧ ¬(¬middle → ¬finalUse)) := by
  refine ⟨by decide, ?_⟩
  unfold restoration at *
  grind

end Talmud.RestoredScript
