import VerifiedTalmud.Catalog
/-! 55b:9–10. Each flag assigns a clause to one of two days, the fourteenth or the intermediate festival days. Abaye puts them on different days. Rava keeps both clauses on the intermediate days. The flag records that the courtyard has become like a barn. -/
namespace Talmud.DungInCourtyard
open Catalog

def paragraph9 : List String := ["גורפין", "מתחת:", "ת\"ר", "הזבל", "שבחצר", "מסלקין", "אותו", "לצדדין", "שברפת", "ושבחצר", "מוציאין", "אותו", "לאשפה"]
def paragraph10 : List String := ["הא", "גופא", "קשיא", "אמרת", "זבל", "שבחצר", "מסלקין", "אותו", "לצדדין", "והדר", "תני", "שברפת", "ושבחצר", "מוציאין", "אותו", "לאשפה", "אמר", "אביי", "לא", "קשיא", "כאן", "בי\"ד", "כאן", "בחולו", "של", "מועד", "רבא", "אמר", "הא", "והא", "בחולו", "של", "מועד", "והכי", "קאמר", "אם", "נעשה", "חצר", "כרפת", "מוציאין", "אותו", "לאשפה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev abayeSplit (a b : Bool) := a != b
abbrev ravaToDump (likeBarn : Bool) := likeBarn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 29).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 39).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["מסלקין", "אותו", "לצדדין"] ∧
     (words.drop 29).take 5 = ["אמר", "אביי", "לא", "קשיא", "כאן"]) ∧
    (abayeSplit a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 7 = ["רבא", "אמר", "הא", "והא", "בחולו", "של", "מועד"] ∧
     (words.drop 48).take 6 = ["אם", "נעשה", "חצר", "כרפת", "מוציאין", "אותו"]) ∧
    (ravaToDump a ≠ ravaToDump b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DungInCourtyard
