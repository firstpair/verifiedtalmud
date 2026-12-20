import VerifiedTalmud.Catalog
/-! 84a:10. Abaye cites the school of Ḥizkiya against a reading that might take a life as well as an eye. The objection hypothesizes a prior assessment. Test the logical gate in that hypothetical reading alone. The cited mishna contemplates an unexpected death even after favorable assessment. Its exemption in the example can coexist with the failed prediction, leaving the argument from risk alone inconclusive. -/
namespace Talmud.TheCounterargumentFromAssessment
open Catalog

def words : List String := ["ומאי", "קושיא", "דלמא", "מימד", "אמדינן", "ליה", "אי", "מצי", "מקבל", "עבדינן", "ואי", "לא", "מצי", "מקבל", "לא", "עבדינן", "ואי", "אמדינן", "דמצי'", "מקבל", "ועבדינן", "ביה", "ונפק", "רוחיה", "אי", "מיית", "לימות", "מי", "לא", "תנן", "גבי", "מלקות", "אמדוהו", "ומת", "תחת", "ידו", "פטור"]
def context84ap9 : List String := ["אביי", "אומר", "אתיא", "מדתני", "דבי", "חזקיה", "דתנא", "דבי", "חזקיה", "(שמות", "כא,", "כד)", "עין", "תחת", "עין", "נפש", "תחת", "נפש", "ולא", "נפש", "ועין", "תחת", "עין", "ואי", "סלקא", "דעתך", "ממש", "זימנין", "דמשכחת", "לה", "עין", "ונפש", "תחת", "עין", "דבהדי", "דעויר", "ליה", "נפקא", "ליה", "נשמתיה"]


def wouldProceed (estimated : Bool) := estimated
def exemptInExample (estimated unexpectedDeath : Bool) := estimated && unexpectedDeath

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context84ap9.drop 0).take 2 = ["אביי", "אומר"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context84ap9.drop 3).take 3 = ["מדתני", "דבי", "חזקיה"]) else
  false

theorem objection (estimate : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (context84ap9.drop 18).take 5 = ["ולא", "נפש", "ועין", "תחת", "עין"] ∧
     (words.drop 2).take 14 = ["דלמא", "מימד", "אמדינן", "ליה", "אי", "מצי", "מקבל", "עבדינן", "ואי", "לא", "מצי", "מקבל", "לא", "עבדינן"]) ∧
    ((wouldProceed estimate = false ↔ estimate = false) ∧ wouldProceed true ≠ wouldProceed false) := by
  refine ⟨by decide, ?_⟩
  cases estimate <;> decide

theorem analogy (fatal : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 27).take 10 = ["מי", "לא", "תנן", "גבי", "מלקות", "אמדוהו", "ומת", "תחת", "ידו", "פטור"]) ∧
    (exemptInExample true fatal = fatal ∧ exemptInExample true true = true ∧ exemptInExample false true = false) := by
  refine ⟨by decide, ?_⟩
  cases fatal <;> decide

end Talmud.TheCounterargumentFromAssessment
