import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 10a:6-7. Rabbi Eliezer distinguishes doubtful entry from doubtful contact.
MODEL: In the rainy-season case assume an unresolved possibility of contact if inside. Test certainty of entry across two candidate histories.
-/
namespace Talmud.EntryContactDistinction
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (a ∧ b)

theorem criterion (a b : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» a b ∧ test «rabbi-eliezer-b-hyrcanus» True b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» a b ∧ ¬test «rabbi-eliezer-b-hyrcanus» (¬a) (¬b) ↔ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.EntryContactDistinction
