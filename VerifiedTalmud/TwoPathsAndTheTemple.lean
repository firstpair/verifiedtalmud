import VerifiedTalmud.Catalog
/-! 19a:6–7. One path is impure. Having walked both, he was certainly impure when he entered. The first tanna holds him liable because one of the two entries was made in impurity. Rabbi Shimon exempts him, and Rabbi Shimon ben Yehuda reports that Rabbi Shimon exempts in every case. -/
namespace Talmud.TwoPathsAndTheTemple
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "שני", "שבילין", "אחד", "טמא", "ואחד", "טהור", "והלך", "בראשון", "ולא", "נכנס", "בשני", "ונכנס", "חייב"]
def paragraph7 : List String := ["הלך", "בראשון", "ונכנס", "הזה", "ושנה", "וטבל", "ואח\"כ", "הלך", "בשני", "ונכנס", "חייב", "ר\"ש", "פוטר", "ורבי", "שמעון", "בן", "יהודה", "פוטר", "בכולן", "משום", "ר'", "שמעון:"]

def words : List String := paragraph6 ++ paragraph7
abbrev liableT (walkedBothFirst enteredAfterEach : Bool) := walkedBothFirst || enteredAfterEach
abbrev liableS (walkedBothFirst enteredAfterEach : Bool) := walkedBothFirst
abbrev liableSY (walkedBothFirst enteredAfterEach : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 29).take 3 = ["שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 1 = ["שמעון:"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["והלך", "בראשון", "ולא", "נכנס", "בשני", "ונכנס", "חייב"]) ∧
    (liableT true e = true ∧ liableS true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w e : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 3 = ["הזה", "ושנה", "וטבל"]) ∧
    (liableT false true = true ∧ liableS false true = false ∧ liableSY w e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.TwoPathsAndTheTemple
