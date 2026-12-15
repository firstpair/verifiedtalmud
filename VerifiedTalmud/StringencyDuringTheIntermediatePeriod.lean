import VerifiedTalmud.Catalog
/-! 48b:17. Fix the examination and the period under discussion. Compare use of the same testimony for a stringent result and for a lenient one. Read Rabbi Yehuda and the intermediate period as one proposed answer. No claim is made that this attribution is unique. -/
namespace Talmud.StringencyDuringTheIntermediatePeriod
open Catalog

def words : List String := ["ונאמנת", "אשה", "להחמיר", "אבל", "לא", "להקל", "האי", "מאן", "קתני", "לה", "איבעית", "אימא", "רבי", "יהודה", "ואתוך", "הפרק"]

abbrev acceptedFor (stringent : Bool) := stringent
abbrev attribution := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ונאמנת", "אשה", "להחמיר", "אבל", "לא", "להקל"]) ∧
    (acceptedFor s ≠ acceptedFor (!s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["איבעית", "אימא", "רבי", "יהודה", "ואתוך", "הפרק"]) ∧
    (attribution = ["איבעית","אימא","רבי","יהודה","ואתוך","הפרק"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringencyDuringTheIntermediatePeriod
