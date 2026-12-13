import VerifiedTalmud.Catalog

namespace Talmud.CourtWordsException
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:2:1–2.
MODELING: Reconstruct the answer to Lakish's objection for the earlier practice. A court is a possible special ground of force. The later reform governs procedure and is not adjudicated as invalidity. -/

def plain (p : Person) (words : Prop) (effective : Prop) := p=«rabbi-shimon-b-lakish» ∧ (words → ¬effective)

def limited (p : Person) (court : Prop) (words : Prop) (effective : Prop) := p=«rabbi-shimon-b-lakish» ∧ (words ∧ ¬court → ¬effective)

def earlier (court : Prop) (cancel : Prop) (effective : Prop) := court ∧ cancel → effective

theorem compatibilityRecovered (court : Prop) (words : Prop) (cancel : Prop) (effective : Prop) : earlier court cancel effective → court → words → cancel → ¬plain «rabbi-shimon-b-lakish» words effective ∧ limited «rabbi-shimon-b-lakish» court words effective := by
  unfold plain limited earlier at *
  grind

theorem reconstructingExceptionalAuthority (court : Prop) (words : Prop) (effective : Prop) : limited «rabbi-shimon-b-lakish» court words effective → words → effective → court := by
  unfold limited at *
  grind

end Talmud.CourtWordsException
