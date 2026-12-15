import VerifiedTalmud.Catalog
/-! 10a:14–16. The flags mark that the rite is indispensable to atonement and that priesthood is written of it. Abaye objected from carrying the limbs to the ramp; the answer is that the rule holds only for a rite that precludes atonement. Collection of the blood is indispensable and priesthood is written of it, and the mishna disqualifies collection with the left hand; Rabbi Shimon (the Tanna, taken as Rabbi Shimon bar Yoḥai) deems it fit, so the Gemara must explain his view. -/
namespace Talmud.LeftHandAndThePriesthood
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "אביי", "הרי", "הולכת", "אברים", "לכבש", "דכתיב", "בהו", "כהונה", "דכתיב", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש", "ותנן", "הרגל", "של", "ימין", "בשמאל", "ובית", "עורה", "לחוץ"]
def paragraph15 : List String := ["כי", "אמרי'", "או", "אצבע", "או", "כהונה", "בדבר", "המעכב", "כפרה"]
def paragraph16 : List String := ["והרי", "קבלה", "דבר", "המעכב", "כפרה", "הוא", "וכתב", "בה", "כהונה", "דכתיב", "(ויקרא", "א,", "ה)", "והקריבו", "בני", "אהרן", "הכהנים", "את", "הדם", "זו", "קבלת", "הדם", "ותנן", "קבל", "בשמאל", "פסל", "ורבי", "שמעון", "מכשיר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev leftDisqualifies (precludesAtonement priesthoodWritten : Bool) : Bool := precludesAtonement && priesthoodWritten

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 69).take 1 = ["שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 3 = ["בדבר", "המעכב", "כפרה"]) ∧
    (leftDisqualifies false p = false ∧ leftDisqualifies true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 65).take 6 = ["קבל", "בשמאל", "פסל", "ורבי", "שמעון", "מכשיר"]) ∧
    (leftDisqualifies true x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LeftHandAndThePriesthood
