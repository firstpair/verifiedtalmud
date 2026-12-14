import VerifiedTalmud.Catalog
/-! 73b:5–7. He saves an idol worshipper at the cost of his life, so neither term excludes idolatry: one excludes the animal, the other Shabbat. The model counts the exclusions still needed beyond the animal case. The flags mark saving an idol worshipper and saving a Shabbat desecrator. Since he derives Shabbat from idolatry, one exclusion serves for the animal and the other is written only because na’ar was written. -/
namespace Talmud.TwoExclusionsForTheSavingRule
open Catalog

def paragraph5 : List String := ["ולר\"ש", "בן", "יוחי", "דאמר", "עובד", "עבודת", "כוכבים", "ניתן", "להצילו", "בנפשו", "למה", "לי", "חד", "למעוטי", "בהמה", "וחד", "למעוטי", "שבת"]
def paragraph6 : List String := ["סד\"א", "תיתי", "שבת", "מחילול", "חילול", "מעבודת", "כוכבים"]
def paragraph7 : List String := ["ולרבי", "אלעזר", "ברבי", "שמעון", "דאמר", "מחלל", "את", "השבת", "ניתן", "להצילו", "בנפשו", "דאתיא", "שבת", "מחילול", "חילול", "מעבודת", "כוכבים", "מאי", "איכא", "למימר", "חד", "מיעוט", "למעוטי", "בהמה", "ואידך", "איידי", "דכתב", "רחמנא", "נער", "כתב", "נמי", "נערה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev exclusionsUsed (idolaterSaved shabbatSaved : Bool) : Nat := (if idolaterSaved then 1 else 0) + (if shabbatSaved then 0 else 1)
abbrev styleOnly (idolaterSaved shabbatSaved : Bool) := idolaterSaved && shabbatSaved

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["בן", "יוחי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 25).take 4 = ["ולרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 12).take 6 = ["חד", "למעוטי", "בהמה", "וחד", "למעוטי", "שבת"]) ∧
    (exclusionsUsed true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 50).take 4 = ["איידי", "דכתב", "רחמנא", "נער"]) ∧
    (styleOnly true true = true ∧ styleOnly i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoExclusionsForTheSavingRule
