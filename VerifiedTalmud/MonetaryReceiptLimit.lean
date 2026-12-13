import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 56a:15-17. Rabbi Yehuda’s monetary stipulation is reconciled with the written receipt requirement by special reinforcement.
MODEL: Let m mean monetary, r special reinforcement and b a written receipt. Compare only the proposed model for these waivers. Do not extend reinforcement to every rabbinic enactment.
-/
namespace Talmud.MonetaryReceiptLimit
open Catalog

def test (v : Person) (m r b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (m ∧ (r → b))

theorem criterion (m r : Prop) :
    test «rabbi-yehudah-b-ilai» m r True ∧ ¬test «rabbi-yehudah-b-ilai» m r False ↔ m ∧ r := by
  simp [test] at * <;> grind

theorem boundary (m b : Prop) :
    (test «rabbi-yehudah-b-ilai» m True b ↔ test «rabbi-yehudah-b-ilai» m False b) ↔ ¬m ∨ b := by
  simp [test] at * <;> grind

end Talmud.MonetaryReceiptLimit
