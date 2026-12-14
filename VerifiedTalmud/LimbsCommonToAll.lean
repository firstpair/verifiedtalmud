import VerifiedTalmud.Catalog
/-! 45a:20–21. The flag records that the limb is common to every person. Add the three parts of the stated number. -/
namespace Talmud.LimbsCommonToAll
open Catalog

def paragraph20 : List String := ["אמר", "רב", "וכולן", "אין", "מטמאין", "באהל", "שנאמר", "(במדבר", "יט,", "יד)", "זאת", "התורה", "אדם", "כי", "ימות", "באהל", "דבר", "השוה", "לכל", "אדם"]
def paragraph21 : List String := ["אמר", "ליה", "אביי", "ובאיש", "ליכא", "והכתיב", "(ישעיהו", "כא,", "ג)", "צירים", "אחזוני", "כצירי", "יולדה", "צירי", "בשר", "והכתיב", "(דניאל", "י,", "טז)", "אדני", "במראה", "נהפכו", "צירי", "הכא", "נמי", "צירי", "בשר", "הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "מאתים", "וארבעים", "ושמנה", "היכי", "משכחת", "לה", "לא", "באיש", "ולא", "באשה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev tent (common : Bool) := common

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["דבר", "השוה", "לכל", "אדם"]) ∧
    (tent c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 54).take 3 = ["מאתים", "וארבעים", "ושמנה"]) ∧
    (a = 200 → b = 40 → c = 8 → a + b + c = 248) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LimbsCommonToAll
