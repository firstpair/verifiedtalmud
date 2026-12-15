import VerifiedTalmud.Catalog
/-! 91b:5–7. The first flag marks Rabbi Yosei’s view, the second the second Pesaḥ, the third a woman joined to a group only as an addition. “The soul” of the second Pesaḥ includes women, as “the number of souls” does for the first. Plain Rabbi Yosei here is the Tanna Rabbi Yosei ben Ḥalafta. The flags are as above. On the first Pesaḥ “man” excludes a woman on her own, but “the number of souls” lets her join as an addition; on the second even that is excluded. ר״ש in this baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.WomenOnTheSecondPesach
open Catalog

def paragraph5 : List String := ["ורבי", "יוסי", "מ\"ט", "דכתיב", "בראשון", "במכסת", "נפשות", "ואפילו", "אשה", "וכתיב", "בפסח", "שני", "(במדבר", "ט,", "יג)", "ונכרתה", "הנפש", "ההיא", "מישראל", "נפש", "ואפילו", "נשים", "ואלא", "חטאו", "ישא", "האיש", "ההוא", "למעוטי", "מאי", "למעוטי", "קטן", "מכרת"]
def paragraph6 : List String := ["ור\"ש", "כתיב", "בראשון", "איש", "איש", "אין", "אשה", "לא", "וכי", "תימא", "אי", "הכי", "אפילו", "טפילה", "נמי", "לא", "אהני", "ליה", "במכסת", "נפשות", "לטפילה"]
def paragraph7 : List String := ["וכ\"ת", "אפילו", "בשני", "נמי", "מיעט", "רחמנא", "בשני", "דכתיב", "חטאו", "ישא", "האיש", "איש", "אין", "אשה", "לא", "ממאי", "קממעיט", "ליה", "אי", "מחיוב", "השתא", "בראשון", "לא", "בשני", "מיבעיא", "אלא", "לאו", "מטפילה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev included (followsYosei secondPesach ancillary : Bool) : Bool := if followsYosei then true else (!secondPesach && ancillary)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ורבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 2 = ["ור\"ש", "כתיב"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 7 = ["ונכרתה", "הנפש", "ההיא", "מישראל", "נפש", "ואפילו", "נשים"]) ∧
    (included true s a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 5 = ["אהני", "ליה", "במכסת", "נפשות", "לטפילה"]) ∧
    (included false false a = a ∧ included false true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WomenOnTheSecondPesach
