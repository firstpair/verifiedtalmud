import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CampEmendation
open Catalog

/- SOURCE: Pesachim 68a:6–7.
MODELING: Initial and corrected assignment of the two clauses in the exchange before Yitzhak bar Avdimi. Model separate compliance at each camp, not the sequence objection itself. -/

def original (inner : Prop) (outer : Prop) := ¬inner ∧ ¬outer

def revised (inner : Prop) (outer : Prop) := ¬outer ∧ ¬inner

def attribution6 : List String := ["תני", "תנא", "קמיה", "דרב", "יצחק", "בר", "אבדימי", "(דברים", "כג,", "יא)", "ויצא", "אל", "מחוץ", "למחנה", "זו", "מחנה", "שכינה", "לא", "יבא", "אל", "תוך", "המחנה", "זו", "מחנה", "לויה", "מכאן", "לבעל", "קרי", "שיצא", "חוץ", "לשתי", "מחנות"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((attribution6.drop 3).take 4 = ["דרב", "יצחק", "בר", "אבדימי"]) else
  false

theorem sameCombinedScope (inner : Prop) (outer : Prop) : (participant «rav-yitzhak-b-avudimi» = true) ∧
    (original inner outer ↔ revised inner outer) := by
  refine ⟨by decide, ?_⟩
  unfold original revised at *
  grind

theorem firstClauseDiagnostic (inner : Prop) (outer : Prop) : (participant «rav-yitzhak-b-avudimi» = true) ∧
    ((inner ↔ ¬outer) → ¬original inner outer ∧ ¬revised inner outer ∧ ¬(¬inner ↔ ¬outer)) := by
  refine ⟨by decide, ?_⟩
  unfold original revised at *
  grind

end Talmud.CampEmendation
