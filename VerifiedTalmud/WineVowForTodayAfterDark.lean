import VerifiedTalmud.Catalog
/-! 60a:8–9. The first flag marks a vow for today, the second that night has fallen; even then he needs a sage to release him. A decree: “today” might be confused with “one day,” which lasts twenty-four hours. The flags mark the word today and that confusion. -/
namespace Talmud.WineVowForTodayAfterDark
open Catalog

def paragraph8 : List String := ["גמ׳", "קונם", "יין", "שאני", "טועם", "כו'", "אמר", "רבי", "ירמיה", "לכשתחשך", "צריך", "שאלה", "לחכם"]
def paragraph9 : List String := ["מאי", "טעמא", "אמר", "רב", "יוסף", "גזירה", "היום", "משום", "יום", "אחד"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsSage (vowedToday afterDark : Bool) := vowedToday && afterDark
abbrev decreeApplies (saidToday confusableWithOneDay : Bool) := saidToday && confusableWithOneDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 3 = ["אמר", "רבי", "ירמיה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 4 = ["לכשתחשך", "צריך", "שאלה", "לחכם"]) ∧
    (needsSage true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 5 = ["גזירה", "היום", "משום", "יום", "אחד"]) ∧
    (decreeApplies true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WineVowForTodayAfterDark
