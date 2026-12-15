import VerifiedTalmud.Catalog
/-! 43a:14. Compare the two assignments in the proposed reading for the daughter described here. Use the inferred rule for these two categories only. -/
namespace Talmud.OwnershipOfFindsAndEarningsAcrossTheFathersDeath
open Catalog

def words : List String := ["אלא", "לאו", "הכי", "קאמר", "מעשה", "ידיה", "כמציאתה", "מה", "מציאתה", "בחיי", "האב", "לאב", "לאחר", "מיתת", "האב", "לעצמה", "אף", "מעשה", "ידיה", "נמי", "בחיי", "האב", "לאב", "לאחר", "מיתת", "האב", "לעצמה", "ש\"מ"]

inductive Asset where | find | earnings deriving DecidableEq
inductive Owner where | father | daughter deriving DecidableEq
abbrev finds (alive : Bool) := if alive then Owner.father else .daughter
abbrev owner (a : Asset) (alive : Bool) := match a with | .find => finds alive | .earnings => if alive then .father else .daughter

theorem textualCase (l : Bool) :
    ((words.drop 4).take 3 = ["מעשה", "ידיה", "כמציאתה"] ∧
     (words.drop 7).take 9 = ["מה", "מציאתה", "בחיי", "האב", "לאב", "לאחר", "מיתת", "האב", "לעצמה"]) ∧
    (owner .earnings l = owner .find l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Asset) :
    ((words.drop 16).take 12 = ["אף", "מעשה", "ידיה", "נמי", "בחיי", "האב", "לאב", "לאחר", "מיתת", "האב", "לעצמה", "ש\"מ"]) ∧
    (owner a true = .father ∧ owner a false = .daughter) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OwnershipOfFindsAndEarningsAcrossTheFathersDeath
