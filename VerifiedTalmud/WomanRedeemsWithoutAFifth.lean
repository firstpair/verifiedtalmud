import VerifiedTalmud.Catalog
/-! 24a:1–2. Rabbi Shimon ben Elazar reports in Rabbi Meir’s name that she does not. The first flag marks a woman, the second Rabbi Meir’s view. The verse says “a man,” not a woman. The first flag marks a man redeeming, the second that the tithe is his own. -/
namespace Talmud.WomanRedeemsWithoutAFifth
open Catalog

def paragraph1 : List String := ["אין", "אשה", "פודה", "מעשר", "שני", "בלא", "חומש", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר'", "מאיר", "אשה", "פודה", "מעשר", "שני", "בלא", "חומש", "היכי", "דמי", "אילימא", "בזוזי", "דבעל", "ומעשר", "דבעל", "שליחותיה", "דבעל", "קא", "עבדה"]
def paragraph2 : List String := ["ואלא", "בזוזי", "דידה", "ומעשר", "דידיה", "איש", "אמר", "רחמנא", "ולא", "אשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev paysFifth (isWoman meirView : Bool) := !(isWoman && meirView)
abbrev fifthApplies (isMan ownTithe : Bool) := isMan && ownTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 3 = ["משום", "ר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["אשה", "פודה", "מעשר", "שני", "בלא", "חומש"]) ∧
    (paysFifth true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 5 = ["איש", "אמר", "רחמנא", "ולא", "אשה"]) ∧
    (fifthApplies false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WomanRedeemsWithoutAFifth
