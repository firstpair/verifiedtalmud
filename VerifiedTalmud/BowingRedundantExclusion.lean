import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 61a:5-6. The proposal made to Abaye that bowing generalizes to honorable worship faces a redundant exclusion.
MODEL: Test the proposed noncustomary case. Let h indicate honor and e inclusion in an independent exclusion. The flag t applies the added verse. The objection concerns inferential scope only.
-/
namespace Talmud.BowingRedundantExclusion
open Catalog

def test (v : Person) (t h e : Prop) := v=«abaye» ∧ (h ∧ ¬(t ∧ e))

def attribution5 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "למאי", "דקאמר", "ליה", "רבא", "בר", "רב", "חנן", "לאביי", "אימא", "יצאה", "השתחואה", "ללמד", "על", "הכלל", "כולו", "(דברים", "יב,", "ל)", "איכה", "יעבדו", "למעוטי", "מאי"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((attribution5.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-unspecified» then decide ((attribution5.drop 4).take 1 = ["לרבינא"]) else
  if p = «rabbah-b-rav-chanan» then decide ((attribution5.drop 8).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  false

theorem criterion (h e : Prop) :
    (participant «rav-aha-of-difti» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rabbah-b-rav-chanan» = true) ∧
    (test «abaye» False h e ∧ ¬test «abaye» True h e ↔ h ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    (participant «rav-aha-of-difti» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rabbah-b-rav-chanan» = true) ∧
    (¬test «abaye» t False e ∧ (test «abaye» t True e ↔ ¬t ∨ ¬e)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BowingRedundantExclusion
