import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57a:20. Abaye grants their righteousness. Rav Yosef identifies a specific failure to mourn Jerusalem. The cited verse addresses mourners. The test concerns this omission alone and makes no prediction of punishment. -/
namespace Talmud.AbayesQuestionAboutJerusalem
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ומאחר", "דהוו", "צדיקים", "כולי", "האי", "מאי", "טעמא", "איענוש", "א\"ל", "משום", "דלא", "איאבול", "על", "ירושלים", "דכתיב", "(ישעיהו", "סו,", "י)", "שמחו", "את", "ירושלם", "וגילו", "בה", "כל", "אוהביה", "שישו", "אתה", "משוש", "כל", "המתאבלים", "עליה:"]

abbrev omission (_righteous mourned : Bool) := !mourned

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 19).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (participant «isaiah» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 5 = ["ומאחר", "דהוו", "צדיקים", "כולי", "האי"] ∧
     (words.drop 13).take 5 = ["משום", "דלא", "איאבול", "על", "ירושלים"]) ∧
    (omission true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 6 = ["שישו", "אתה", "משוש", "כל", "המתאבלים", "עליה:"]) ∧
    (omission r true = false ∧ omission r false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayesQuestionAboutJerusalem
