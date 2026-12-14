import VerifiedTalmud.Catalog
/-! 129b:14–16. The flag marks the cord of twins, who pull at each other. Count delivering, cutting the cord, washing, salting and swaddling as one each. -/
namespace Talmud.CordOfTwins
open Catalog

def paragraph14 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "הלכה", "כר'", "יוסי"]
def paragraph15 : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "מודים", "חכמים", "לר'", "יוסי", "בטבור", "של", "שני", "תינוקות", "שחותכין", "מ\"ט", "דמנתחי", "אהדדי"]
def paragraph16 : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "כל", "האמור", "בפרשת", "תוכחה", "עושין", "לחיה", "בשבת", "שנאמר", "(יחזקאל", "טז,", "ד)", "ומולדותיך", "ביום", "הולדת", "אותך", "לא", "כרת", "שרך", "ובמים", "לא", "רחצת", "למשעי", "והמלח", "לא", "המלחת", "והחתל", "לא", "חתלת"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev sagesCut (twins : Bool) := twins

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "הלכה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["בטבור", "של", "שני", "תינוקות", "שחותכין"]) ∧
    (sagesCut t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 7 = ["כל", "האמור", "בפרשת", "תוכחה", "עושין", "לחיה", "בשבת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CordOfTwins
