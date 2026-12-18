import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnrecognizedScholar
open Catalog

/- SOURCE: Ketubot 62b:13–14.
MODELING: Hama bar Bisa's family episode supplies a counterexample to the necessity of his presence for a son of this quality. His own conditional wish is weaker than necessity. -/

def episode (p : Person) (away : Prop) (son : Prop) (incisive : Prop) := p=«rabbi-hama-b-bisa» ∧ away ∧ son ∧ incisive

def necessary (away : Prop) (son : Prop) (incisive : Prop) := son ∧ incisive → ¬away

def surmise (away : Prop) (son : Prop) (incisive : Prop) := ¬away → son ∧ incisive

def attribution13 : List String := ["רבי", "חמא", "בר", "ביסא", "אזיל", "יתיב", "תרי", "סרי", "שני", "בבי", "מדרשא", "כי", "אתא", "אמר", "לא", "איעביד", "כדעביד", "בן", "חכינאי", "עייל", "יתיב", "במדרשא", "שלח", "לביתיה", "אתא", "ר'", "אושעיא", "בריה", "יתיב", "קמיה", "הוה", "קא", "משאיל", "ליה", "שמעתא", "חזא", "דקא", "מתחדדי", "שמעתיה", "חלש", "דעתיה", "אמר", "אי", "הואי", "הכא", "הוה", "לי", "זרע", "כי", "האי"]
def attribution14 : List String := ["על", "לביתיה", "על", "בריה", "קם", "קמיה", "הוא", "סבר", "למשאליה", "שמעתתא", "קא", "בעי", "אמרה", "ליה", "דביתהו", "מי", "איכא", "אבא", "דקאים", "מקמי", "ברא", "קרי", "עליה", "רמי", "בר", "חמא", "(קהלת", "ד,", "יב)", "החוט", "המשולש", "לא", "במהרה", "ינתק", "זה", "ר'", "אושעיא", "בנו", "של", "רבי", "חמא", "בר", "ביסא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-hakhinai» then decide ((attribution13.drop 17).take 2 = ["בן", "חכינאי"]) else
  if p = «rabbi-oshaya» then decide ((attribution13.drop 26).take 2 = ["אושעיא", "בריה"]) else
  if p = «rami-b-hama» then decide ((attribution14.drop 23).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem revealedCounterexample (away : Prop) (son : Prop) (incisive : Prop) : (participant «rabbi-hananyah-b-hakhinai» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rami-b-hama» = true) ∧
    (episode «rabbi-hama-b-bisa» away son incisive → ¬necessary away son incisive ∧ surmise away son incisive) := by
  refine ⟨by decide, ?_⟩
  unfold episode necessary surmise at *
  grind

theorem roleOfRecognition (away : Prop) (son : Prop) (incisive : Prop) : (participant «rabbi-hananyah-b-hakhinai» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rami-b-hama» = true) ∧
    (away → incisive → (¬necessary away son incisive ↔ son)) := by
  refine ⟨by decide, ?_⟩
  unfold necessary at *
  grind

end Talmud.UnrecognizedScholar
