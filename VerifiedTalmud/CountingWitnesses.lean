import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 5:2:3. Rav places the school dispute in overall totals. Rabbi Yoḥanan places it in enumerated testimony.
MODEL: Track whether a common obligation is recognized in the reported cases. A positive flag does not identify the exact amount in the enumerated example.
-/
namespace Talmud.CountingWitnesses
open Catalog

def test (v : Person) (overall hillel : Prop) := (v=«rav» ∧ overall ∧ hillel) ∨ (v=«rabbi-yochanan-b-napacha» ∧ (overall ∨ hillel))

theorem divergence (o h : Prop) :
    test «rabbi-yochanan-b-napacha» o h ∧ ¬test «rav» o h ↔ (o ↔ ¬h) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem settled (o : Prop) :
    ((test «rav» o True ↔ test «rav» o False) ↔ ¬o) ∧ ((test «rabbi-yochanan-b-napacha» o True ↔ test «rabbi-yochanan-b-napacha» o False) ↔ o) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CountingWitnesses
