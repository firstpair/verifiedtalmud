import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RiceInference
open Catalog
set_option autoImplicit false

def rice (p : Person) (l m : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬l ∧ ¬m ∨ p=«rabbi-yohanan-b-nuri» ∧ l ∧ m

def attribution7 : List String := ["מנהני", "מילי", "אמר", "רבי", "שמעון", "בן", "לקיש", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "וכן", "תנא", "דבי", "ר'", "אליעזר", "בן", "יעקב", "אמר", "קרא", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "שבעת", "ימים", "תאכל", "עליו", "מצות", "דברים", "הבאים", "לידי", "חימוץ", "אדם", "יוצא", "בהן", "ידי", "חובתו", "במצה", "יצאו", "אלו", "שאין", "באין", "לידי", "חימוץ", "אלא", "לידי", "סירחון"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution7.drop 9).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  if p = «eliezer-ben-yaakov-pesachim-grain» then decide ((attribution7.drop 14).take 5 = ["דבי", "ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem resolve (l m : Prop) (x : rice «rabbi-shimon-b-lakish» l m ∨ rice «rabbi-yohanan-b-nuri» l m) (v : m) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «eliezer-ben-yaakov-pesachim-grain» = true) ∧
    (l ∧ rice «rabbi-yohanan-b-nuri» l m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold rice at *
  grind

theorem exclude (l m : Prop) (a : l ↔ ¬m) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «eliezer-ben-yaakov-pesachim-grain» = true) ∧
    (¬rice «rabbi-shimon-b-lakish» l m ∧ ¬rice «rabbi-yohanan-b-nuri» l m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold rice at *
  grind

end Talmud.RiceInference
