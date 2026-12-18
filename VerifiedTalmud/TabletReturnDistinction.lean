import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 87b:22. Alexandri counts the writing among three returns, while the tablets break and the letters fly away.
MODEL: Compare a reading requiring the carrier’s survival with a reading requiring only the writing’s return. Hold the two other returns fixed.
-/
namespace Talmud.TabletReturnDistinction
open Catalog

def test (v : Person) (requireCarrier intact writing : Prop) := v=«rabbi-alexandri» ∧ writing ∧ (requireCarrier → intact)

def attribution22 : List String := ["והיינו", "דרבי", "אלכסנדרי", "דאמר", "שלשה", "חזרו", "למטעתן", "אלו", "הן", "ישראל", "כסף", "מצרים", "וכתב", "לוחות", "ישראל", "הא", "דאמרן", "כסף", "מצרים", "דכתיב", "(מלכים", "א", "יד,", "כה)", "ויהי", "בשנה", "החמישית", "למלך", "רחבעם", "עלה", "שישק", "מלך", "מצרים", "על", "ירושלים", "וגו'", "כתב", "הלוחות", "דכתיב", "(דברים", "ט,", "יז)", "ואשברם", "לעיניכם", "תנא", "לוחות", "נשברו", "ואותיות", "פורחות"]

def participant (p : Person) : Bool :=
  if p = «rehoboam» then decide ((attribution22.drop 27).take 2 = ["למלך", "רחבעם"]) else
  if p = «shisak» then decide ((attribution22.drop 30).take 1 = ["שישק"]) else
  false

theorem criterion (i w : Prop) :
    (participant «rehoboam» = true ∧
     participant «shisak» = true) ∧
    (test «rabbi-alexandri» False i w ∧ ¬test «rabbi-alexandri» True i w ↔ w ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r : Prop) :
    (participant «rehoboam» = true ∧
     participant «shisak» = true) ∧
    (test «rabbi-alexandri» r False True ↔ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TabletReturnDistinction
