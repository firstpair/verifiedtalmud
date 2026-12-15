import VerifiedTalmud.Catalog
/-! 58b:3–5. The flags mark that we follow Rava and, for Abaye, the version that he imposes one set. Rava imposes four: for leaven, for honey, for a mixture of leaven and for a mixture of honey. Abaye says one is not flogged for a general prohibition. One version has him concede one set, the other none. -/
namespace Talmud.LeavenAndHoneyOnTheAltar
open Catalog

def paragraph3 : List String := ["איתמר", "המעלה", "משאור", "ומדבש", "על", "גבי", "המזבח", "אמר", "רבא", "לוקה", "משום", "שאור", "ולוקה", "משום", "דבש", "לוקה", "משום", "עירובי", "שאור", "ומשום", "עירובי", "דבש"]
def paragraph4 : List String := ["אביי", "אמר", "אין", "לוקין", "על", "לאו", "שבכללות"]
def paragraph5 : List String := ["איכא", "דאמרי", "חדא", "מיהא", "לקי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev lashSetsFor (ravaView abayeOne : Bool) : Nat := if ravaView then 4 else if abayeOne then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 7 = ["לוקה", "משום", "עירובי", "שאור", "ומשום", "עירובי", "דבש"]) ∧
    (lashSetsFor true o = 4) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 3 = ["חדא", "מיהא", "לקי"]) ∧
    (lashSetsFor false o = 1 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LeavenAndHoneyOnTheAltar
