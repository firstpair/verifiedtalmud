import VerifiedTalmud.Catalog
/-! 58a:10. Compare the month tokens of the joint teaching with those in the subsequent explanation, omitting the date hidden by the abbreviation. Use seven days per week and the fifteenth as the Passover anchor for Rabban Shimon ben Gamliel’s interval. The Sivan explanation is referred back separately. -/
namespace Talmud.TwoFirstOfMonthTithingDates
open Catalog

def words : List String := ["ר'", "אלעזר", "ור\"ש", "אומרים", "באחד", "בניסן", "בא'", "בסיון", "וכו':", "בא'", "בניסן", "כרשב\"ג", "דאמר", "ב'", "שבתות", "בא'", "בסיון", "כדאמרן"]

abbrev dates := [words[5]?,words[7]?]
abbrev explained := [words[10]?,words[16]?]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 0).take 2 = ["ר'", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ור\"ש"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 8 = ["ר'", "אלעזר", "ור\"ש", "אומרים", "באחד", "בניסן", "בא'", "בסיון"] ∧
     (words.drop 9).take 3 = ["בא'", "בניסן", "כרשב\"ג"]) ∧
    (dates = [some "בניסן",some "בסיון"] ∧ explained = dates) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 3 = ["דאמר", "ב'", "שבתות"] ∧
     (words.drop 15).take 3 = ["בא'", "בסיון", "כדאמרן"]) ∧
    (d + 2 * 7 = 15 ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoFirstOfMonthTithingDates
