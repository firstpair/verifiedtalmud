import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 68b:1-2. Rabban Yohanan ben Zakkai’s ordinance addresses carrying last year’s dawn rule into a rebuilt Temple.
MODEL: Compare the two underlying triggers before the protective enactment. Where the offering exists require its performance. In its absence use dawn.
-/
namespace Talmud.RebuiltTempleTransferError
open Catalog

def test (v : Person) (o d p : Prop) := v=«rabban-yochanan-b-zakkai» ∧ ((o ∧ p) ∨ (¬o ∧ d))

theorem criterion (d p : Prop) :
    test «rabban-yochanan-b-zakkai» False d p ∧ ¬test «rabban-yochanan-b-zakkai» True d p ↔ d ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (o d p : Prop) (h : p → d) :
    (test «rabban-yochanan-b-zakkai» o d p ∧ test «rabban-yochanan-b-zakkai» (¬o) d p ↔ p) := by
  simp [test] at * <;> grind

end Talmud.RebuiltTempleTransferError
