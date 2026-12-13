import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 45a:11-13. Rav Ashi and Rabbi Yose read the bull in Ezekiel as an inauguration offering.
MODEL: Treat the apparent conflict as requiring one occasion and opposed classifications. Compare Ezra’s inauguration with the recurring New Moon service.
-/
namespace Talmud.EzraInaugurationReading
open Catalog

def test (v : Person) (inauguration regular : Prop) := (v=«rav-ashi» ∨ v=«rabbi-yose-b-chalafta») ∧ inauguration ∧ ¬regular

theorem resolution (i r : Prop) (h : test «rav-ashi» i r ∨ test «rabbi-yose-b-chalafta» i r) :
    ¬(i ↔ r) ∧ (test «rav-ashi» i r ↔ test «rabbi-yose-b-chalafta» i r) := by
  simp [test,«rav-ashi»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem nonunique :
    ¬∀ i r, ¬(i ↔ r) → test «rav-ashi» i r := by
  intro h; have k:=h False True (by simp); simp [test] at k

end Talmud.EzraInaugurationReading
