import VerifiedTalmud.Catalog
/-! 61b:22–23. Compare an unwitting act with and without the additional legal lapse. The first flag selects Rabbi’s view. The fields denote the female goat for an established offense and eligibility for a provisional guilt offering in the corresponding doubt case. -/
namespace Talmud.AbayesComparisonOfTwoKindsOfError
open Catalog

def paragraph22 : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "כהן", "משיח", "בעבודת", "כוכבים", "רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר"]
def paragraph23 : List String := ["ושוין", "שבשעירה", "כיחיד", "ושוין", "שאין", "מביא", "אשם", "תלוי"]

def words : List String := paragraph22 ++ paragraph23
abbrev voices := («abaye»,«rabi»)
abbrev offering (rabbi error lapse : Bool) := error && (rabbi || lapse)
abbrev outcome (r e l : Bool) := (offering r e l, false)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 10).take 1 = ["רבי"]) else
  false

theorem textualCase (e l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ואמר", "אביי", "מנא", "אמינא", "לה"] ∧
     (words.drop 10).take 8 = ["רבי", "אומר", "בשגגת", "מעשה", "וחכמים", "אומרים", "בהעלם", "דבר"]) ∧
    (voices = («abaye»,«rabi») ∧ (offering true e l ≠ offering false e l ↔ e = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 8 = ["ושוין", "שבשעירה", "כיחיד", "ושוין", "שאין", "מביא", "אשם", "תלוי"]) ∧
    (outcome r true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayesComparisonOfTwoKindsOfError
