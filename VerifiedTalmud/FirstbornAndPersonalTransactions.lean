import VerifiedTalmud.Catalog
/-! 71a:9–10. Classify designation of one’s own firstborn and handling one’s own business as personal matters. Assume the capacity check described in the aligned explanation. Only the personal transaction can pass both tests. -/
namespace Talmud.FirstbornAndPersonalTransactions
open Catalog

def paragraph9 : List String := ["והא", "קתני", "ירושות", "אמר", "רבי", "אבהו", "ירושת", "בנו", "הבכור"]
def paragraph10 : List String := ["קתני", "מיהת", "למשאות", "ולמתנות", "מאי", "לאו", "לעלמא", "לא", "לדידיה"]

def words : List String := paragraph9 ++ paragraph10
inductive Case where | ownFirstborn | ownTrade | otherTrade deriving DecidableEq
abbrev personal (c : Case) := c != .otherTrade
abbrev usable (c : Case) (competent : Bool) := competent && personal c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 3 = ["והא", "קתני", "ירושות"] ∧
     (words.drop 6).take 3 = ["ירושת", "בנו", "הבכור"] ∧
     (words.drop 16).take 2 = ["לא", "לדידיה"]) ∧
    (personal .ownFirstborn = true ∧ personal .ownTrade = true ∧ personal .otherTrade = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 7 = ["למשאות", "ולמתנות", "מאי", "לאו", "לעלמא", "לא", "לדידיה"]) ∧
    (usable .otherTrade c = false ∧ usable .ownTrade c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FirstbornAndPersonalTransactions
