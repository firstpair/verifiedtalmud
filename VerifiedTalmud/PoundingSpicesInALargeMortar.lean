import VerifiedTalmud.Catalog
/-! 14a:11–13. The first flag marks a large mortar, the second pounding to make tisni. The baraita means: one does not make tisni because one does not pound in a mortar. The baraita forbidding the mortar speaks of a large mortar; a small one is permitted. -/
namespace Talmud.PoundingSpicesInALargeMortar
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "אין", "עושין", "טיסני", "ואין", "כותשין", "במכתשת", "תרתי", "הכי", "קאמר", "מה", "טעם", "אין", "עושין", "טיסני", "לפי", "שאין", "כותשין", "במכתשת"]
def paragraph12 : List String := ["ולימא", "אין", "כותשין", "במכתשת", "אי", "תני", "אין", "כותשין", "במכתשת", "הוה", "אמינא", "ה\"מ", "במכתשת", "גדולה", "אבל", "במכתשת", "קטנה", "אימא", "שפיר", "דמי", "קמ\"ל"]
def paragraph13 : List String := ["והתניא", "אין", "כותשין", "במכתשת", "גדולה", "אבל", "כותשין", "במכתשת", "קטנה", "אמר", "אביי", "כי", "תניא", "נמי", "מתניתא", "מכתשת", "גדולה", "תניא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mayPound (largeMortar forTisni : Bool) : Bool := !largeMortar

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 50).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["אין", "עושין", "טיסני", "ואין", "כותשין", "במכתשת"]) ∧
    (mayPound true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 50).take 9 = ["אמר", "אביי", "כי", "תניא", "נמי", "מתניתא", "מכתשת", "גדולה", "תניא"]) ∧
    (mayPound false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoundingSpicesInALargeMortar
