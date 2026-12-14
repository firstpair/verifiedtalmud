import VerifiedTalmud.Catalog
/-! 39b:6–7. The flag distinguishes one commandment from another. Rabbi Yaakov, whose view this is, is not linked because the plain name is not settled in the catalog. The flags record this world and the resurrection. The two commandments are the examples named in the paragraph. -/
namespace Talmud.RewardNotInThisWorld
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "מתניתין", "דעבדין", "ליה", "יום", "טב", "ויום", "ביש", "רבא", "אמר", "הא", "מני", "רבי", "יעקב", "היא", "דאמר", "שכר", "מצוה", "בהאי", "עלמא", "ליכא"]
def paragraph7 : List String := ["דתניא", "רבי", "יעקב", "אומר", "אין", "לך", "כל", "מצוה", "ומצוה", "שכתובה", "בתורה", "שמתן", "שכרה", "בצדה", "שאין", "תחיית", "המתים", "תלויה", "בה", "בכיבוד", "אב", "ואם", "כתיב", "(דברים", "ה,", "טז)", "למען", "יאריכון", "ימיך", "ולמען", "ייטב", "לך", "בשילוח", "הקן", "כתיב", "(דברים", "כב,", "ז)", "למען", "ייטב", "לך", "והארכת", "ימים"]

def words : List String := paragraph6 ++ paragraph7
abbrev rewardHere (_commandment : Bool) := false
abbrev fulfilled (_thisWorld resurrection : Bool) := resurrection

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["שכר", "מצוה", "בהאי", "עלמא", "ליכא"]) ∧
    (rewardHere a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 5 = ["שאין", "תחיית", "המתים", "תלויה", "בה"] ∧
     (words.drop 41).take 4 = ["בכיבוד", "אב", "ואם", "כתיב"] ∧
     (words.drop 54).take 3 = ["בשילוח", "הקן", "כתיב"]) ∧
    (fulfilled w r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.RewardNotInThisWorld
