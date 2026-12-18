import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 45a:11-13. Rav Ashi and Rabbi Yose read the bull in Ezekiel as an inauguration offering.
MODEL: Treat the apparent conflict as requiring one occasion and opposed classifications. Compare Ezra’s inauguration with the recurring New Moon service.
-/
namespace Talmud.EzraInaugurationReading
open Catalog

def test (v : Person) (inauguration regular : Prop) := (v=«rav-ashi» ∨ v=«rabbi-yose-b-chalafta») ∧ inauguration ∧ ¬regular

def attribution13 : List String := ["תניא", "נמי", "הכי", "רבי", "יהודה", "אומר", "פרשה", "זו", "אליהו", "עתיד", "לדורשה", "אמר", "לו", "ר'", "יוסי", "מלואים", "הקריבו", "בימי", "עזרא", "כדרך", "שהקריבו", "בימי", "משה", "אמר", "לו", "תנוח", "דעתך", "שהנחת", "דעתי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution13.drop 3).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «ezra» then decide ((attribution13.drop 17).take 3 = ["בימי", "עזרא", "כדרך"]) else
  false

theorem resolution (i r : Prop) (h : test «rav-ashi» i r ∨ test «rabbi-yose-b-chalafta» i r) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «ezra» = true) ∧
    (¬(i ↔ r) ∧ (test «rav-ashi» i r ↔ test «rabbi-yose-b-chalafta» i r)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-ashi»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem nonunique :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «ezra» = true) ∧
    (¬∀ i r, ¬(i ↔ r) → test «rav-ashi» i r) := by
  refine ⟨by decide, ?_⟩
  intro h; have k:=h False True (by simp); simp [test] at k

end Talmud.EzraInaugurationReading
