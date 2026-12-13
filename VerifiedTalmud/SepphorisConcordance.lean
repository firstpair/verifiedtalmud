import VerifiedTalmud.Catalog

namespace Talmud.SepphorisConcordance
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:8:3.
MODELING: Both witnesses report a local practice following Shimon. Treat acceptance of either report as sufficient evidence for that practice, not for universal adoption elsewhere. -/

def first (hunaAccepted : Prop) (localPractice : Prop) := hunaAccepted → localPractice

def second (p : Person) (zeiraAccepted : Prop) (localPractice : Prop) := p=«rav-zera» ∧ (zeiraAccepted → localPractice)

theorem refutingThePractice (hunaAccepted : Prop) (zeiraAccepted : Prop) (localPractice : Prop) : first hunaAccepted localPractice → second «rav-zera» zeiraAccepted localPractice → ¬localPractice → ¬hunaAccepted ∧ ¬zeiraAccepted := by
  unfold first second at *
  grind

theorem localScopeSurvives (hunaAccepted : Prop) (zeiraAccepted : Prop) (localPractice : Prop) (universal : Prop) : first hunaAccepted localPractice → second «rav-zera» zeiraAccepted localPractice → hunaAccepted ∨ zeiraAccepted → ¬universal → localPractice ∧ ¬(localPractice → universal) := by
  unfold first second at *
  grind

end Talmud.SepphorisConcordance
