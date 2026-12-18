import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 112b:2-3. Rabbi Abbahu’s precedent for immediate removal is challenged by the father’s established possession.
MODEL: Compare extending removal unconditionally with limiting it where inherited possession does not support the minor. Hold the unresolved claim fixed.
-/
namespace Talmud.MinorFieldPossession
open Catalog

def test (v : Person) (r f m : Prop) := v=«rabbi-abahu» ∧ (m ∧ (r → ¬f))

def attribution2 : List String := ["אדהכי", "איגלגל", "מילתא", "אתא", "ומטא", "לקמיה", "דרבי", "אבהו", "אמר", "לא", "שמיע", "לכו", "הא", "דרב", "יוסף", "בר", "חמא", "א\"ר", "אושעיא", "דאמר", "רב", "יוסף", "בר", "חמא", "אמר", "רבי", "אושעיא", "תינוק", "שתקף", "בעבדיו", "וירד", "לתוך", "שדה", "של", "חבירו", "ואמר", "שלי", "הוא", "אין", "אומרים", "נמתין", "עד", "שיגדיל", "אלא", "מוציאין", "מידו", "מיד", "ולכשיגדיל", "יביא", "עדים", "ונראה"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chama» then decide ((attribution2.drop 20).take 4 = ["רב", "יוסף", "בר", "חמא"]) else
  if p = «rabbi-oshaya» then decide ((attribution2.drop 25).take 2 = ["רבי", "אושעיא"]) else
  false

theorem criterion (f m : Prop) :
    (participant «rav-yosef-b-chama» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (test «rabbi-abahu» False f m ∧ ¬test «rabbi-abahu» True f m ↔ f ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r m : Prop) :
    (participant «rav-yosef-b-chama» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (test «rabbi-abahu» r False m ∧ ¬test «rabbi-abahu» r True m ↔ r ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MinorFieldPossession
