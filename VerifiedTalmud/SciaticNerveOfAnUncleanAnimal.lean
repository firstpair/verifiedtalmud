import VerifiedTalmud.Catalog
/-! 100b:7–8. The flag marks that we follow Rabbi Yehuda, who imposes two sets of lashes, one for the nerve and one for non-kosher meat; Rabbi Shimon exempts him entirely. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. The flags mark that the two prohibitions arrive together and that the nerve prohibition applies to a fetus. Then the nerve prohibition does not come on top of an existing one; both start at once. -/
namespace Talmud.SciaticNerveOfAnUncleanAnimal
open Catalog

def paragraph7 : List String := ["וסבר", "ר'", "יהודה", "אין", "בגידין", "בנותן", "טעם", "והתניא", "האוכל", "גיד", "הנשה", "של", "בהמה", "טמאה", "ר'", "יהודה", "מחייב", "שתים", "ור\"ש", "פוטר"]
def paragraph8 : List String := ["לעולם", "קסבר", "יש", "בגידין", "בנותן", "טעם", "וקסבר", "נוהג", "בשליל", "דאיסור", "גיד", "ואיסור", "טומאה", "בהדי", "הדדי", "קאתי"]

def words : List String := paragraph7 ++ paragraph8
abbrev lashSets (yehudahView : Bool) : Nat := if yehudahView then 2 else 0
abbrev bothTakeEffect (simultaneous appliesToFetus : Bool) : Bool := simultaneous && appliesToFetus

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 4 = ["ר'", "יהודה", "מחייב", "שתים"]) ∧
    (lashSets y = 2 ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 7 = ["דאיסור", "גיד", "ואיסור", "טומאה", "בהדי", "הדדי", "קאתי"]) ∧
    (bothTakeEffect s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.SciaticNerveOfAnUncleanAnimal
