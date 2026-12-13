import VerifiedTalmud.Catalog

namespace Talmud.InvisibleTextTest
open Catalog

/- SOURCE: Gittin 19b:13–16.
MODELING: On the qualified reading of Shmuel, a positive test creates concern rather than proof of legibility at delivery. Assume previously legible text would be recoverable by this test. -/

def test (p : Person) (emerged : Prop) (concern : Prop) := p=«shmuel-(amora)» ∧ (concern ↔ emerged)

def recovery (emerged : Prop) (earlier : Prop) := earlier → emerged

theorem negativeResult (emerged : Prop) (earlier : Prop) (concern : Prop) : test «shmuel-(amora)» emerged concern → recovery emerged earlier → ¬emerged → ¬earlier ∧ ¬concern := by
  unfold test recovery at *
  grind

theorem positiveDoesNotSettleTiming (emerged : Prop) (concern : Prop) : test «shmuel-(amora)» emerged concern → concern → recovery emerged True ∧ recovery emerged False := by
  unfold test recovery at *
  grind

end Talmud.InvisibleTextTest
