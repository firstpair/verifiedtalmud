import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:1:7. The comparison of Rabbi Yehuda to Rabbi Eliezer is questioned because permission below a road might fall short of permanent ownership.
MODEL: In the proposed analogy let p be permitted use, t permanent title, b bringing and d the declaration. Assume use permits bringing, title adds declaration, and model the challenged implication u from use to title. No ruling beyond this argument.
-/
namespace Talmud.RoadSubsoilOwnership
open Catalog

def test (v w : Person) (p t b d u : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((p → b) ∧ (t ∧ b → d) ∧ (u ∧ p → t))

theorem criterion (p t b d u : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehudah-b-ilai» p t b d u) (h : p) (k : ¬d) :
    b ∧ ¬t ∧ ¬u := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t b d u : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehudah-b-ilai» True t b d u) :
    test «rabbi-eliezer-b-hyrcanus» «rabbi-yehudah-b-ilai» True t b False u ↔ ¬t ∧ ¬u := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RoadSubsoilOwnership
