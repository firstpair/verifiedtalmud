import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 35a:9-11. Rabbi Natan reads Rabbi Eliezer’s permission to finish as leaving the courtyard or waiting until after Sabbath.
MODEL: Compare the two interrupted clusters. Let c select the courtyard episode, o outside, a after Sabbath and f permission to finish. Keep each episode independent of the other restriction.
-/
namespace Talmud.ClusterResumption
open Catalog

def test (v w : Person) (c o a f : Prop) := v=«rabbi-natan-habavli» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ ((c → (f ↔ o)) ∧ (¬c → (f ↔ a)))

theorem criterion (o a f : Prop) :
    test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» True o a f ∧ test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» False o a f ↔ (o ↔ a) ∧ (a ↔ f) := by
  simp [test,«rabbi-natan-habavli»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (c o : Prop) :
    test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» c o False False ∧ test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» c o True True ↔ ¬c := by
  simp [test,«rabbi-natan-habavli»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.ClusterResumption
