import VerifiedTalmud.Catalog
/-! 113b:5–6. The first flag marks actual robbery; the second marks a Hebrew slave whose body the master owns. Rava holds that the Hebrew slave’s body is acquired, so taking him by force is robbery. -/
namespace Talmud.RobberyOrAbrogatedLoan
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רבא", "לא", "קשיא", "כאן", "בגזילו", "וכאן", "בהפקעת", "הלוואתו"]
def paragraph6 : List String := ["א\"ל", "אביי", "עבד", "עברי", "הפקעת", "הלוואתו", "הוא", "רבא", "לטעמיה", "דאמר", "רבא", "עבד", "עברי", "גופו", "קנוי"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenAgainstGentile (actualRobbery bodyAcquired : Bool) := actualRobbery || bodyAcquired

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["כאן", "בגזילו", "וכאן", "בהפקעת", "הלוואתו"]) ∧
    (forbiddenAgainstGentile true false = true ∧ forbiddenAgainstGentile false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["עבד", "עברי", "גופו", "קנוי"]) ∧
    (forbiddenAgainstGentile false true = true ∧ forbiddenAgainstGentile r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RobberyOrAbrogatedLoan
