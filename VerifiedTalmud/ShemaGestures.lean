import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShemaGestures
open Catalog
set_option autoImplicit false

def gesture (p : Person) (f g : Prop) := p=«rav» ∧ (g → ¬f)

def attribution6 : List String := ["א\"ר", "זכריה", "בן", "קבוטל", "וכו'", "מתני", "ליה", "רב", "חנן", "בר", "רבא", "לחייא", "בר", "רב", "קמיה", "דרב", "א\"ר", "זכריה", "בן", "קפוטל", "ומחוי", "ליה", "רב", "בידיה", "קבוטל", "ונימא", "ליה", "מימר", "ק\"ש", "הוה", "קרי"]
def attribution7 : List String := ["וכי", "האי", "גוונא", "מי", "שרי", "והא\"ר", "יצחק", "בר", "שמואל", "בר", "מרתא", "הקורא", "את", "שמע", "לא", "ירמוז", "בעיניו", "ולא", "יקרוץ", "בשפתותיו", "ולא", "יורה", "באצבעותיו", "ותניא", "רבי", "אלעזר", "חסמא", "אומר", "הקורא", "את", "שמע", "ומרמז", "בעיניו", "ומקרץ", "בשפתותיו", "ומראה", "באצבעו", "עליו", "הכתוב", "אומר", "(ישעיהו", "מג,", "כב)", "ולא", "אותי", "קראת", "יעקב"]

def participant (p : Person) : Bool :=
  if p = «zekharya-b-kevutal» then decide ((attribution6.drop 1).take 3 = ["זכריה", "בן", "קבוטל"]) else
  if p = «rav-hanan-b-rabbah» then decide ((attribution6.drop 7).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  if p = «rav-hiyya-b-rav» then decide ((attribution6.drop 11).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((attribution7.drop 6).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rabbi-elazar-hisma» then decide ((attribution7.drop 24).take 3 = ["רבי", "אלעזר", "חסמא"]) else
  if p = «isaiah» then decide ((attribution7.drop 40).take 1 = ["(ישעיהו"]) else
  if p = «jacob» then decide ((attribution7.drop 46).take 1 = ["יעקב"]) else
  false

theorem identify (f : Prop) : (participant «zekharya-b-kevutal» = true ∧
     participant «rav-hanan-b-rabbah» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «rav-yitzhak-b-shmuel-b-marta» = true ∧
     participant «rabbi-elazar-hisma» = true ∧
     participant «isaiah» = true ∧
     participant «jacob» = true) ∧
    (gesture «rav» f True ∧ gesture «rav» f False ↔ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold gesture at *
  grind

theorem silence (f g : Prop) (x : gesture «rav» f g) (y : gesture «rav» (¬f) g) : (participant «zekharya-b-kevutal» = true ∧
     participant «rav-hanan-b-rabbah» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «rav-yitzhak-b-shmuel-b-marta» = true ∧
     participant «rabbi-elazar-hisma» = true ∧
     participant «isaiah» = true ∧
     participant «jacob» = true) ∧
    (¬g ∧ gesture «rav» True False) := by
  refine ⟨by decide, ?_⟩
  unfold gesture at *
  grind

end Talmud.ShemaGestures
