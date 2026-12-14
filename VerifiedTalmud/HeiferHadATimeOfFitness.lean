import VerifiedTalmud.Catalog
/-! 81b:12–13. Each case could have been the one where the other side concedes, so both statements are needed. The flags mark the two cases recorded. Rabbi Shimon (in a baraita, taken as Rabbi Shimon bar Yoḥai): the heifer once had a time when it was fit to eat. The first flag marks such a time, the second slaughter that does not make the animal fit. -/
namespace Talmud.HeiferHadATimeOfFitness
open Catalog

def paragraph12 : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "רבי", "יוחנן", "אבל", "בהא", "אימא", "מודי", "לרבי", "שמעון", "בן", "לקיש", "צריכא"]
def paragraph13 : List String := ["ופרת", "חטאת", "שחיטה", "שאינה", "ראויה", "היא", "והתניא", "רבי", "שמעון", "אומר", "פרה", "מטמאה", "טומאת", "אוכלין", "הואיל", "והיתה", "לה", "שעת", "הכושר"]

def words : List String := paragraph12 ++ paragraph13
abbrev bothNeeded (caseOne caseTwo : Bool) : Nat := (if caseOne then 1 else 0) + (if caseTwo then 1 else 0)
abbrev foodImpure (hadFitness slaughterUnfit : Bool) := hadFitness || !slaughterUnfit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 5 = ["מודי", "לרבי", "שמעון", "בן", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 4 = ["והתניא", "רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 8 = ["אבל", "בהא", "אימא", "מודי", "לרבי", "שמעון", "בן", "לקיש"]) ∧
    (bothNeeded true true = 2 ∧ bothNeeded a b ≤ 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f u : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 9 = ["פרה", "מטמאה", "טומאת", "אוכלין", "הואיל", "והיתה", "לה", "שעת", "הכושר"]) ∧
    (foodImpure true u = true ∧ (foodImpure f u = false ↔ f = false ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases u <;> decide

end Talmud.HeiferHadATimeOfFitness
