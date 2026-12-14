import VerifiedTalmud.Catalog
/-! 19a:2–4. The first flag marks that “hand” is stated for the rite, the second Rabbi Shimon’s view. “Hand” is not stated for collection, so for Rabbi Shimon collecting with the left is valid; the Rabbis disqualify it. Rabbi Shimon of the baraita (written ר"ש) is taken to be Rabbi Shimon bar Yoḥai. On whether a verse is read with what precedes it and with what follows it: for Rabbi Shimon only with what follows. -/
namespace Talmud.HandNotStatedForCollection
open Catalog

def paragraph2 : List String := ["וסבר", "ר\"ש", "מקרא", "נדרש", "לפניו", "ולאחריו", "והתניא", "(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת", "באצבעו", "ונתן", "על", "קרנות", "המזבח", "באצבעו", "ולקח", "מלמד", "שלא", "תהא", "קבלה", "אלא", "בימין", "באצבעו", "ונתן", "מלמד", "שלא", "תהא", "נתינה", "אלא", "בימין"]
def paragraph3 : List String := ["אר\"ש", "וכי", "נאמר", "יד", "בקבלה", "הואיל", "ולא", "נאמר", "יד", "בקבלה", "קיבל", "בשמאל", "כשר"]
def paragraph4 : List String := ["ואמר", "אביי", "במקרא", "נדרש", "לפניו", "ולאחריו", "קא", "מיפלגי", "(ור\"ש", "סבר", "לאחריו", "נדרש", "ולפניו", "אין", "נדרש)"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev leftInvalid (handStated shimonView : Bool) := handStated || !shimonView
abbrev interpretedFor (before shimonView : Bool) := !before || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["וסבר", "ר\"ש", "מקרא"]) else
  if p = «abaye» then decide ((words.drop 48).take 3 = ["ואמר", "אביי", "במקרא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 40).take 8 = ["הואיל", "ולא", "נאמר", "יד", "בקבלה", "קיבל", "בשמאל", "כשר"]) ∧
    (leftInvalid false true = false ∧ leftInvalid false false = true ∧ leftInvalid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 6 = ["במקרא", "נדרש", "לפניו", "ולאחריו", "קא", "מיפלגי"]) ∧
    (interpretedFor true true = false ∧ interpretedFor false true = true ∧ interpretedFor true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandNotStatedForCollection
