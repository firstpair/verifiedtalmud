import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 12a:14-16. Rav Yosef adduces one board for the inlet, but Abaye cites a special leniency for water.
MODEL: Contrast one board throughout with a two-board requirement outside the exception.
-/
namespace Talmud.WaterInletException
open Catalog

def test (v : Person) (w : Prop) (n : Nat) := v=«rav-yosef-b-chiyya» ∧ 1≤n ∨ v=«abaye» ∧ (2≤n ∨ w ∧ 1≤n)

def attribution14 : List String := ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "חצר", "ניתרת", "בפס", "אחד", "אמר", "ליה", "אביי", "לרב", "יוסף", "מי", "אמר", "שמואל", "הכי", "והא", "אמר", "ליה", "שמואל", "לרב", "חנניה", "בר", "שילא", "את", "לא", "תעביד", "עובדא", "אלא", "או", "ברוב", "דופן", "או", "בשני", "פסין"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution14.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution14.drop 6).take 3 = ["אמר", "שמואל", "חצר"]) else
  if p = «rav-hananya-bar-sheila» then decide ((attribution14.drop 25).take 4 = ["לרב", "חנניה", "בר", "שילא"]) else
  false

theorem criterion (w : Prop) (n : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-hananya-bar-sheila» = true) ∧
    (test «rav-yosef-b-chiyya» w n ∧ ¬test «abaye» w n ↔ ¬w ∧ n=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (n : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-hananya-bar-sheila» = true) ∧
    ((test «rav-yosef-b-chiyya» True n ↔ test «abaye» True n) ∧ (test «abaye» True n ∧ ¬test «abaye» False n ↔ n=1)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.WaterInletException
