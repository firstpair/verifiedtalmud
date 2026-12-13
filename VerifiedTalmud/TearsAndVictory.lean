import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 52a:2-4. Rabbi Yehuda explains why both groups weep despite opposite histories.
MODEL: Use a mountain for the successful and a hair for the unsuccessful. Test what can be inferred from tears alone.
-/
namespace Talmud.TearsAndVictory
open Catalog

def test (v : Person) (overcame mountain cries : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (mountain ↔ overcame) ∧ cries

theorem projection (o c : Prop) :
    (∃ m, test «rabbi-yehudah-b-ilai» o m c) ↔ c := by
  constructor
  · rintro ⟨m,h⟩; exact h.2.2
  · intro h; exact ⟨o,rfl,Iff.rfl,h⟩

theorem contrast (a b m n c : Prop) (h : test «rabbi-yehudah-b-ilai» a m c) (k : test «rabbi-yehudah-b-ilai» b n c) :
    (a ↔ b) ↔ (m ↔ n) := by
  simp [test] at * <;> grind

end Talmud.TearsAndVictory
