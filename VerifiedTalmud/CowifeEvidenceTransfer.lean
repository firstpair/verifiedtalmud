import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:5:2. Rabbi Elazar distinguishes conflicting witness accounts from the co-wife case when describing a concession.
MODEL: Compare the obstacle created by discordant reports when each counts against the other versus when neither does. No resolution of the earlier competing reports about Rabbi Meir.
-/
namespace Talmud.CowifeEvidenceTransfer
open Catalog

def test (v : Person) (e c d : Prop) := v=«rabbi-elazar-b-pedat» ∧ (e ∧ c ∧ d)

theorem criterion (c d : Prop) :
    test «rabbi-elazar-b-pedat» True c d ∧ ¬test «rabbi-elazar-b-pedat» False c d ↔ c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (e c : Prop) :
    (test «rabbi-elazar-b-pedat» e c True ↔ test «rabbi-elazar-b-pedat» e c False) ↔ ¬e ∨ ¬c := by
  simp [test] at * <;> grind

end Talmud.CowifeEvidenceTransfer
