import VerifiedTalmud.Catalog
/-! 7b:12–13. The first flag marks a delay for an optional matter, the second that the rule is learned from leprosy of houses, where the priest may delay. For Abaye only the reading of the verses differs. Leprosy of houses is a novelty, so nothing is derived from it: an optional matter does not justify delay. Rabbi Yehuda is the Tanna of the baraita. -/
namespace Talmud.DelayingTheLeprosyExamination
open Catalog

def paragraph12 : List String := ["מאי", "בינייהו", "אמר", "אביי", "משמעות", "דורשין", "איכא", "בינייהו", "ורבא", "אמר", "דבר", "הרשות", "איכא", "בינייהו"]
def paragraph13 : List String := ["ורבי", "יהודה", "מהתם", "לא", "גמרינן", "דחידוש", "הוא"]

def words : List String := paragraph12 ++ paragraph13
abbrev delayAllowed (optional derivedFromHouses : Bool) := !optional || derivedFromHouses

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["ורבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["ורבא", "אמר", "דבר", "הרשות", "איכא", "בינייהו"]) ∧
    (delayAllowed true h = h ∧ delayAllowed false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["מהתם", "לא", "גמרינן", "דחידוש", "הוא"]) ∧
    (delayAllowed true false = false ∧ delayAllowed o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DelayingTheLeprosyExamination
