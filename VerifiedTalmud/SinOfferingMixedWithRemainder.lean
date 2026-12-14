import VerifiedTalmud.Catalog
/-! 81b:11–12. The flags mark whether each blood is presented above the red line. An external sin offering goes above, the remainder at the base, so their sites differ. The first flag selects the view that the remainder is indispensable, the second that only part of it is missing. Even on that view a partial lack does not block atonement. -/
namespace Talmud.SinOfferingMixedWithRemainder
open Catalog

def paragraph11 : List String := ["כי", "אתא", "רב", "יצחק", "בר", "יוסף", "אמר", "אמרי", "במערבא", "הכא", "במאי", "עסקינן", "כגון", "דאיערב", "חטאת", "החיצונה", "בשירים"]
def paragraph12 : List String := ["א\"ל", "אביי", "ונימא", "מר", "כגון", "דאיערב", "בשירים", "דלמא", "הא", "קמ\"ל", "אפילו", "למ\"ד", "שירים", "מעכבין", "חסרו", "אין", "מעכבין"]

def words : List String := paragraph11 ++ paragraph12
abbrev siteMatches (aboveA aboveB : Bool) : Bool := aboveA == aboveB
abbrev blocked (indispensableView lackingOnlyPartly : Bool) : Bool := indispensableView && !lackingOnlyPartly

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 2).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אביי", "ונימא", "מר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["כגון", "דאיערב", "חטאת", "החיצונה", "בשירים"]) ∧
    (siteMatches true false = false ∧ siteMatches true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v l : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 3 = ["חסרו", "אין", "מעכבין"]) ∧
    (blocked v true = false ∧ (blocked v l = true ↔ v = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases l <;> decide

end Talmud.SinOfferingMixedWithRemainder
