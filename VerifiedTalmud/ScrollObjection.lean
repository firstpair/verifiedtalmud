import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 103a:16-18. Rav Yosef distinguishes sacred rabbinic restrictions by place. Abaye replies that the retained scroll is outside that restriction.
MODEL: Fix the karmelit threshold. Test when a permitted action outside could serve as a counterexample.
-/
namespace Talmud.ScrollObjection
open Catalog

def test (v : Person) (restricted held : Prop) := (v=«rav-yosef-b-chiyya» ∧ restricted) ∨ (v=«abaye» ∧ (held → ¬restricted))

def attribution17 : List String := ["יתיב", "אביי", "וקאמר", "להא", "שמעתא", "איתיביה", "רב", "ספרא", "לאביי", "היה", "קורא", "בספר", "על", "האסקופה", "ונתגלגל", "הספר", "מידו", "גוללו", "אצלו", "והא", "הכא", "דשבות", "דמקדש", "במדינה", "הוא", "ולא", "גזרי'", "דילמא", "נפיל", "ואתי", "לאיתויי"]

def participant (p : Person) : Bool :=
  if p = «rav-safra» then decide ((attribution17.drop 6).take 2 = ["רב", "ספרא"]) else
  false

theorem outside (r h : Prop) :
    (participant «rav-safra» = true) ∧
    ((test «rav-yosef-b-chiyya» r h ∧ test «abaye» r h) ↔ r ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem dismiss (r h : Prop) (h' : test «abaye» r h) (k : h) :
    (participant «rav-safra» = true) ∧
    (¬test «rav-yosef-b-chiyya» r h ∧ ¬test «rav-yosef-b-chiyya» r False) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ScrollObjection
