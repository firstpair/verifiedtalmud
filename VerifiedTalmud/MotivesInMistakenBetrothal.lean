import VerifiedTalmud.Catalog

namespace Talmud.MotivesInMistakenBetrothal
open Catalog

/- SOURCE: Kiddushin 53b:2–4.
MODELING: Test the opposed assignments of joint unwillingness versus unwillingness of the woman alone. Leave the generic Jacob unlinked. The two reports agree on the result, not its explanation. -/

def reported (p : Person) (titheBoth : Prop) (sacredBoth : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (titheBoth ↔ ¬sacredBoth)

def jeremiah (p : Person) (titheBoth : Prop) (sacredBoth : Prop) := p=«rabbi-yirmeyah» ∧ ¬titheBoth ∧ sacredBoth

def reverseView (titheBoth : Prop) (sacredBoth : Prop) := titheBoth ∧ ¬sacredBoth

theorem completeAlternatives (titheBoth : Prop) (sacredBoth : Prop) : reported «rabbi-yochanan-b-napacha» titheBoth sacredBoth ↔ (jeremiah «rabbi-yirmeyah» titheBoth sacredBoth ∨ reverseView titheBoth sacredBoth) := by
  unfold reported jeremiah reverseView at *
  grind

theorem oneResolvedReason (titheBoth : Prop) (sacredBoth : Prop) : reported «rabbi-yochanan-b-napacha» titheBoth sacredBoth → (jeremiah «rabbi-yirmeyah» titheBoth sacredBoth ↔ ¬titheBoth) ∧ (reverseView titheBoth sacredBoth ↔ titheBoth) := by
  unfold reported jeremiah reverseView at *
  grind

end Talmud.MotivesInMistakenBetrothal
