import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MeritAndStudy
open Catalog
set_option autoImplicit false

/-! Sotah 21a:10–11 and 14–15. Distinguish protection
from misfortune, rescue from wrongdoing, and retention of merit.
Test consequences within the named explanations. -/
inductive Reading where | broad | narrow

def author : Reading → Person
  | .broad => «rav-yosef-b-chiyya»
  | .narrow => «rava»

/-- This predicate concerns rescue from wrongdoing only.
Prior merit is assumed. -/
def saves (v : Reading) (torah active : Prop) :=
  match v with
  | .broad => torah ∨ active
  | .narrow => torah ∧ active

def attribution10 : List String := ["א\"ר", "יוסף", "מצוה", "בעידנא", "דעסיק", "בה", "מגנא", "ומצלא", "בעידנא", "דלא", "עסיק", "בה", "אגוני", "מגנא", "אצולי", "לא", "מצלא", "תורה", "בין", "בעידנא", "דעסיק", "בה", "ובין", "בעידנא", "דלא", "עסיק", "בה", "מגנא", "ומצלא"]
def attribution11 : List String := ["מתקיף", "לה", "רבה", "אלא", "מעתה", "דואג", "ואחיתופל", "מי", "לא", "עסקי", "בתורה", "אמאי", "לא", "הגינה", "עלייהו", "אלא", "אמר", "רבא", "תורה", "בעידנא", "דעסיק", "בה", "מגנא", "ומצלא", "בעידנא", "דלא", "עסיק", "בה", "אגוני", "מגנא", "אצולי", "לא", "מצלא", "מצוה", "בין", "בעידנא", "דעסיק", "בה", "בין", "בעידנא", "דלא", "עסיק", "בה", "אגוני", "מגנא", "אצולי", "לא", "מצלא"]
def attribution12 : List String := ["רבינא", "אמר", "לעולם", "זכות", "תורה", "ודקאמרת", "אינה", "מצווה", "ועושה", "נהי", "דפקודי", "לא", "מפקדא", "באגרא", "דמקרין", "ומתניין", "בנייהו", "ונטרן", "להו", "לגברייהו", "עד", "דאתו", "מבי", "מדרשא", "מי", "לא", "פלגאן", "בהדייהו"]
def attribution13 : List String := ["מאי", "פרשת", "דרכים", "א\"ר", "חסדא", "זה", "ת\"ח", "ויום", "מיתה", "רב", "נחמן", "בר", "יצחק", "אמר", "זה", "ת\"ח", "ויראת", "חטא", "מר", "זוטרא", "אמר", "זה", "ת\"ח", "דסלקא", "ליה", "שמעתתא", "אליבא", "דהלכתא"]
def attribution14 : List String := ["ד\"א", "עבירה", "מכבה", "מצוה", "ואין", "עבירה", "מכבה", "תורה", "א\"ר", "יוסף", "דרשיה", "רבי", "מנחם", "בר", "יוסי", "להאי", "קרא", "כי", "סיני", "ואילמלא", "דרשוה", "דואג", "ואחיתופל", "הכי", "לא", "רדפו", "בתר", "דוד", "דכתיב", "(תהלים", "עא,", "יא)", "לאמר", "אלהים", "עזבו", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution10.drop 0).take 2 = ["א\"ר", "יוסף"]) else
  if p = «rava» then decide ((attribution11.drop 17).take 1 = ["רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution11.drop 2).take 1 = ["רבה"]) else
  if p = «doeg» then decide ((attribution11.drop 5).take 1 = ["דואג"]) else
  if p = «achitofel» then decide ((attribution11.drop 6).take 1 = ["ואחיתופל"]) else
  if p = «ravina-unspecified» then decide ((attribution12.drop 0).take 1 = ["רבינא"]) else
  if p = «rav-chisda» then decide ((attribution13.drop 3).take 2 = ["א\"ר", "חסדא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution13.drop 9).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «mar-zutra» then decide ((attribution13.drop 18).take 2 = ["מר", "זוטרא"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((attribution14.drop 11).take 4 = ["רבי", "מנחם", "בר", "יוסי"]) else
  if p = «king-david» then decide ((attribution14.drop 27).take 1 = ["דוד"]) else
  false

theorem separation (v w : Reading) (hv : author v = «rav-yosef-b-chiyya»)
    (hw : author w = «rava») (t a : Prop) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((saves v t a ∧ ¬ saves w t a) ↔ ¬ (t ↔ a)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;>
    simp [author,«rav-yosef-b-chiyya»,«rava»,saves] at *
  grind

theorem agreement (t a : Prop) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rava» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    ((∀ v, saves v t a) ↔ t ∧ a) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact fun h => h .narrow
  · rintro h v
    cases v <;> simp [saves,h]

/-- Neither scholar's activity at the relevant moment is
specified merely by calling him a scholar. -/
def fits (r : Reading) (studying : Person → Prop) :=
  ¬ saves r True (studying «doeg») ∧ ¬ saves r True (studying «achitofel»)

theorem named_counterexamples (v : Reading) (active : Person → Prop) :
    (participant «rabbah-b-nachmani» = true ∧
     author .broad = «rav-yosef-b-chiyya») ∧
    (fits v active ↔ author v = «rava» ∧ ¬ active «doeg» ∧ ¬ active «achitofel») := by
  refine ⟨by unfold author; decide, ?_⟩
  cases v <;> simp [fits,saves,author,«rava»,«rav-yosef-b-chiyya»]

theorem no_schedule (v : Reading) :
    (participant «rava» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «doeg» = true ∧
     participant «achitofel» = true) ∧
    ((∃ active, fits v active) ↔ author v ≠ «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,h⟩
    have k := (named_counterexamples v a).2.mp h
    rw [k.1]
    decide
  · intro h
    refine ⟨fun _ => False,?_⟩
    cases v <;> simp [author,fits,saves] at *

/-- The contrast between Menahem's reading and the inference
ascribed to Doeg and Ahithophel about David. -/
def retained (reader subject : Person) (torah deed : Person → Prop) (sin : Prop) :=
  (reader = «rabbi-menahem-b-r-yose» ∧ torah subject) ∨
  (¬ sin ∧ (torah subject ∨ deed subject))

theorem disputed_retention (t d : Person → Prop) (sin : Prop) :
    ((attribution14.drop 8).take 2 = ["א\"ר","יוסף"] ∧
     author .broad = «rav-yosef-b-chiyya») ∧
    ((retained «rabbi-menahem-b-r-yose» «king-david» t d sin ∧
     ¬ retained «doeg» «king-david» t d sin ∧
     ¬ retained «achitofel» «king-david» t d sin) ↔ sin ∧ t «king-david») := by
  refine ⟨by unfold author; decide, ?_⟩
  simp [retained,«rabbi-menahem-b-r-yose»,«doeg»,«achitofel»]
  grind

theorem retained_without_rescue (v : Reading) (h : author v = «rava»)
    (p : Person) (t d : Person → Prop) (study : t p) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-nahman-b-yitzhak» = true ∧
     participant «mar-zutra» = true) ∧
    (retained «rabbi-menahem-b-r-yose» p t d True ∧ ¬ saves v True False) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [author,«rav-yosef-b-chiyya»,«rava»,saves,retained,study] at *

end Talmud.MeritAndStudy
