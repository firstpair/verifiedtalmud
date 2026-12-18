import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19a:1–5. TRANSMISSION Compare the reports with the qualifying posts either present or absent. Ignore the separate case of the wall visible only from the inside. -/
namespace Talmud.PorticoReports
open Catalog

inductive Version where | sura | pumbedita deriving DecidableEq

abbrev fit (v : Version) (p : Person) (posts : Bool) :=
  match v with
  | .sura => posts = true ∨ p = «abaye»
  | .pumbedita => posts = true ∧ p = «abaye»

def attribution1 : List String := ["כי", "פליגי", "אליבא", "דרב", "אביי", "כרב", "ורבא", "אמר", "לך", "עד", "כאן", "לא", "אמר", "רב", "התם", "אלא", "דמחיצות", "לאכסדרה", "הוא", "דעבידי", "אבל", "הכא", "דלאו", "להכי", "עבידי", "לא"]
def attribution5 : List String := ["רב", "אשי", "אשכחיה", "לרב", "כהנא", "דקא", "מסכך", "על", "גבי", "אכסדרה", "שאין", "לה", "פצימין", "אמר", "ליה", "לא", "סבר", "מר", "הא", "דאמר", "רבא", "יש", "לה", "פצימין", "כשרה", "אין", "לה", "פצימין", "פסולה", "אחוי", "ליה", "נראה", "מבפנים", "ושוה", "מבחוץ"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution1.drop 3).take 1 = ["דרב"]) else
  if p = «rav-ashi» then decide ((attribution5.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution5.drop 3).take 2 = ["לרב", "כהנא"]) else
  false

theorem pointOfDispute (v : Version) (b : Bool) :
    (participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((fit v «abaye» b ∧ ¬fit v «rava» b) ↔ (v = .sura ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem crossed (b : Bool) : (participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    (fit .sura «rava» b ↔ fit .pumbedita «abaye» b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem recover (v : Version) (p : Person) (hp : p = «abaye» ∨ p = «rava») :
    (participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((∀ b, fit v p b) ↔ v = .sura ∧ p = «abaye») := by
  refine ⟨by decide, ?_⟩
  rcases hp with rfl|rfl <;> cases v <;> decide

end Talmud.PorticoReports
