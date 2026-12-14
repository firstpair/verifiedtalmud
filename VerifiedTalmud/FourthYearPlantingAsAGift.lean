import VerifiedTalmud.Catalog
/-! 54b:12–13. On Rabbi Meir’s view fourth-year produce is sacred like second tithe and cannot be given as a gift. The flags are Rabbi Meir’s view and that the produce was already fruit when given. He gave it at the bud stage, before it was fruit, against Rabbi Yosei, who counts the bud as fruit. -/
namespace Talmud.FourthYearPlantingAsAGift
open Catalog

def paragraph12 : List String := ["ת\"ש", "הפודה", "נטע", "רבעי", "שלו", "מוסיף", "עליו", "חמישיתו", "בין", "משלו", "בין", "שניתן", "לו", "במתנה", "מני", "אילימא", "ר\"מ", "מי", "מצי", "יהיב", "ליה", "והא", "גמרי", "'", "קודש", "קודש", "ממעשר", "אלא", "לאו", "ר'", "יהודה"]
def paragraph13 : List String := ["לעולם", "ר\"מ", "והכא", "במאי", "עסקינן", "כגון", "דיהיב", "כשהוא", "סמדר", "ודלא", "כר'", "יוסי", "דאמר", "סמדר", "אסור", "מפני", "שהוא", "פרי"]

def words : List String := paragraph12 ++ paragraph13
abbrev giftPossible (meirView isFruitWhenGiven : Bool) : Bool := !meirView || !isFruitWhenGiven
abbrev fruitAtBudStage (yoseiView : Bool) : Bool := yoseiView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 4 = ["אלא", "לאו", "ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 41).take 3 = ["כר'", "יוסי", "דאמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 4 = ["אלא", "לאו", "ר'", "יהודה"]) ∧
    (giftPossible false f = true ∧ giftPossible true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 4 = ["כגון", "דיהיב", "כשהוא", "סמדר"]) ∧
    (giftPossible true (fruitAtBudStage false) = true ∧ giftPossible true (fruitAtBudStage true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourthYearPlantingAsAGift
