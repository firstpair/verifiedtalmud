import VerifiedTalmud.Catalog
/-! 4b:10–11. Rabbi Meir counts two sets of forty, one for “you shall not bear false witness” and one for “as he conspired”; the Rabbis count one set. The first flag marks Rabbi Meir’s view, the second that the warning comes from “you shall not bear false witness”; for him it comes from “those who remain shall hear and fear” instead. -/
namespace Talmud.WarningForConspiringWitnesses
open Catalog

def paragraph10 : List String := ["ורבנן", "האי", "(שמות", "כ,", "יג)", "לא", "תענה", "ברעך", "עד", "שקר", "מאי", "דרשי", "ביה"]
def paragraph11 : List String := ["ההוא", "מיבעי", "ליה", "לאזהרה", "לעדים", "זוממין", "ורבי", "מאיר", "אזהרה", "לעדים", "זוממין", "מנא", "ליה", "אמר", "רבי", "ירמיה", "נפקא", "ליה", "(דברים", "יט,", "כ)", "מוהנשארים", "ישמעו", "ויראו", "ולא", "יוסיפו", "עוד"]

def words : List String := paragraph10 ++ paragraph11
abbrev lashes (meirView : Bool) : Nat := if meirView then 80 else 40
abbrev warningFrom (meirView usesFalseWitness : Bool) := meirView != usesFalseWitness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 3 = ["ורבי", "מאיר", "אזהרה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 26).take 3 = ["אמר", "רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 8 = ["לא", "תענה", "ברעך", "עד", "שקר", "מאי", "דרשי", "ביה"]) ∧
    (lashes true = 80 ∧ lashes false = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 34).take 3 = ["מוהנשארים", "ישמעו", "ויראו"]) ∧
    (warningFrom true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WarningForConspiringWitnesses
