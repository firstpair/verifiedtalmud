import VerifiedTalmud.Catalog
/-! 72b:5–8. With frequent contact fixed, test the stated frequency of the source as the first condition of this rabbinic decree. For the same source compare frequent contact with bedding and seats against the less frequent contact in the question. -/
namespace Talmud.TwoFrequencyTestsForTheDecree
open Catalog

def paragraph5 : List String := ["מאי", "שנא", "איהו", "דלא", "מטמא", "משכב", "ומושב", "ומאי", "שנא", "איהי", "דמטמיא", "ליה"]
def paragraph6 : List String := ["איהו", "דלא", "שכיחי", "ביה", "דמים", "לא", "גזור", "ביה", "רבנן", "איהי", "דשכיחי", "בה", "דמים", "גזור", "בה", "רבנן"]
def paragraph7 : List String := ["ומאי", "שנא", "משכב", "ומושב", "דמטמיא", "ליה", "ומאי", "שנא", "בועל", "דלא", "מטמיא", "ליה"]
def paragraph8 : List String := ["משכב", "ומושב", "דשכיח", "מטמיא", "ליה", "בועל", "דלא", "שכיח", "לא", "מטמיא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev decree (frequentSource frequentContact : Bool) := frequentSource && frequentContact

theorem textualCase (f : Bool) :
    ((words.drop 12).take 9 = ["איהו", "דלא", "שכיחי", "ביה", "דמים", "לא", "גזור", "ביה", "רבנן"] ∧
     (words.drop 21).take 7 = ["איהי", "דשכיחי", "בה", "דמים", "גזור", "בה", "רבנן"]) ∧
    (decree f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 40).take 10 = ["משכב", "ומושב", "דשכיח", "מטמיא", "ליה", "בועל", "דלא", "שכיח", "לא", "מטמיא"]) ∧
    (decree true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoFrequencyTestsForTheDecree
