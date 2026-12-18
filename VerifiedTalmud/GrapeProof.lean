import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrapeProof
open Catalog

/- SOURCE: Chullin 36b:6–8.
MODELING: Use Hillel’s initial answer and Shammai’s affirmative answer, without making silence a separate ruling. Abaye separates a rabbinic basis for suspension from a Torah basis needed to resolve the stronger question. -/

def susceptible (p : Person) (rabbinic torah : Prop) :=
  torah ∨ (p=Person.shammai ∧ rabbinic)
def resolves (p : Person) (torah : Prop) := p=abaye ∧ torah

def attribution6 : List String := ["אמר", "רבי", "זירא", "ת\"ש", "הבוצר", "לגת", "שמאי", "אומר", "הוכשר", "הלל", "אומר", "לא", "הוכשר", "ושתיק", "ליה", "הלל", "לשמאי", "אמאי", "והא", "לאו", "אוכל", "הבא", "במים", "הוא", "אמר", "ליה", "אביי", "עשאוהו", "כהכשר", "מים", "מדרבנן"]
def attribution7 : List String := ["א\"ל", "רב", "יוסף", "אמינא", "לך", "אנא", "הוכשרו", "בשחיטה", "ואת", "אמרת", "לי", "עשאוהו", "כהכשר", "מים", "ואמר", "לך", "רבי", "זירא", "ואמרת", "ליה", "עשאוהו", "כהכשר", "מים", "לר\"ש", "בן", "לקיש", "נמי", "עשאוהו", "כהכשר", "מים"]
def attribution8 : List String := ["אמר", "ליה", "אטו", "ר'", "שמעון", "בן", "לקיש", "לתלות", "קמיבעיא", "ליה", "כי", "קא", "מיבעיא", "ליה", "לשרוף"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution7.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution8.drop 3).take 4 = ["ר'", "שמעון", "בן", "לקיש"]) else
  false

theorem contrast (r t : Prop) :
    (participant «rav-zera» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((susceptible Person.shammai r t ∧ ¬susceptible Person.hillel r t) ↔ r ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  have ne : Person.hillel ≠ Person.shammai := by decide
  unfold susceptible
  grind

theorem gap (r t : Prop) :
    (participant «rav-zera» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((susceptible Person.shammai r t ∧ ¬resolves abaye t) ↔
    susceptible Person.shammai r t ∧ ¬susceptible Person.hillel r t) := by
  refine ⟨by decide, ?_⟩
  rw [(contrast r t).2]
  unfold susceptible resolves
  grind

theorem weakerEvidence :
    (participant «rav-zera» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (¬∃ f : Prop → Prop, ∀ r t, f (susceptible Person.shammai r t) ↔ resolves abaye t) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have x := h True False
  have y := h False True
  simp [susceptible,resolves] at x y
  contradiction

end Talmud.GrapeProof
