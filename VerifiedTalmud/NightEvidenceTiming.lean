import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 38a:10-11. Rav Nahman bar Yitzhak argues that a later finding need not establish a terminal sign.
MODEL: Model evidence as an interval of possible times from the start through the end. Contrast admitting earlier signs with requiring the final instant, without resolving subsequent objections.
-/
namespace Talmud.NightEvidenceTiming
open Catalog

def test (v : Person) (l u e : Nat) := v=«rav-nahman-b-yitzhak» ∧ (l≤u ∧ u≤e)

def attribution11 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "מנא", "אמינא", "לה", "דתנן", "אמר", "ר\"ש", "השוחט", "בלילה", "ולמחר", "מצא", "כתלים", "מלאים", "דם", "כשרה", "שזינקה", "וכמדת", "ר\"א", "ואמר", "שמואל", "כותלי", "בית", "שחיטה", "שנינו", "אי", "אמרת", "בשלמא", "בתחלת", "שחיטה", "שפיר", "אלא", "אי", "אמרת", "בסוף", "שחיטה", "ליחוש", "דלמא", "בתחלת", "שחיטה", "זינקה"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 8).take 2 = ["אמר", "ר\"ש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution11.drop 19).take 2 = ["וכמדת", "ר\"א"]) else
  if p = «shmuel-(amora)» then decide ((attribution11.drop 21).take 2 = ["ואמר", "שמואל"]) else
  false

theorem criterion  (l u e : Nat) (h : test «rav-nahman-b-yitzhak» l u e) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((∀ t, l≤t → t≤u → t=e) ↔ l=e) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro q
    exact q l (Nat.le_refl _) h.2.1
  · simp [test] at * <;> grind

theorem boundary (l u e : Nat) (h : test «rav-nahman-b-yitzhak» l u e) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((l≤e ∧ e≤u) ∧ l<e ↔ u=e ∧ l<u) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.NightEvidenceTiming
