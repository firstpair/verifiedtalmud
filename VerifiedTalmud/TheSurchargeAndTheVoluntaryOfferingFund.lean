import VerifiedTalmud.Catalog
/-! 108a:5–6. This isolates the second objection to bar Padda’s allocation of the collection boxes. True selects Rabbi Meir and false Rabbi Eliezer. The latter assigns the surcharge to voluntary offerings. -/
namespace Talmud.TheSurchargeAndTheVoluntaryOfferingFund
open Catalog

def paragraph5 : List String := ["כבר", "פדא", "נמי", "לא", "אמרי", "מותרות", "כולהו", "נמי", "מותרות"]
def paragraph6 : List String := ["מעה", "נמי", "לשקלים", "אזלא", "דתניא", "להיכן", "קלבון", "זה", "הולך", "לשקלים", "דברי", "ר'", "מאיר", "ר'", "אליעזר", "אומר", "לנדבה"]

def words : List String := paragraph5 ++ paragraph6
inductive Fund60 where | shekels | voluntary deriving DecidableEq
open Fund60
abbrev destination60 (meir : Bool) := if meir then shekels else voluntary

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 0).take 2 = ["כבר", "פדא"]) else
  if p = «rabbi-meir» then decide ((words.drop 21).take 1 = ["מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «bar-padda» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["כבר", "פדא", "נמי", "לא", "אמרי"] ∧
     (words.drop 9).take 4 = ["מעה", "נמי", "לשקלים", "אזלא"]) ∧
    (destination60 true ≠ voluntary) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 12 = ["להיכן", "קלבון", "זה", "הולך", "לשקלים", "דברי", "ר'", "מאיר", "ר'", "אליעזר", "אומר", "לנדבה"]) ∧
    (destination60 m = voluntary ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheSurchargeAndTheVoluntaryOfferingFund
