import VerifiedTalmud.Catalog
/-! 67a:3–5. The first flag marks valid betrothal, the second a transgression in the marriage. Where betrothal is valid and there is no transgression, the offspring follows the male; this accords with Rabbi Dostai ben Rabbi Yehuda (catalog entry rabbi-dostai-b-yehuda, assumed to be him). The mishna may be Rabbi Yosei’s. The flags are as before. “Wherever” in the first clause includes this case too: betrothal without transgression, where the child follows the male given valid betrothal. -/
namespace Talmud.OffspringFollowsTheMaleWithoutTransgression
open Catalog

def paragraph3 : List String := ["ואיבעית", "אימא", "לעולם", "רבי", "יוסי", "היא", "ותנא", "איזו", "זו", "למעוטי"]
def paragraph4 : List String := ["ואיזו", "זו", "ותו", "לא", "והרי", "חלל", "שנשא", "בת", "ישראל", "דיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר", "הא", "לא", "קשיא", "כר'", "דוסתאי", "בן", "ר'", "יהודה", "ס\"ל"]
def paragraph5 : List String := ["והרי", "ישראל", "שנשא", "חללה", "דיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר", "תנא", "כל", "מקום", "דרישא", "לאתויי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev followsMale (validBetrothal transgression : Bool) : Bool := validBetrothal && !transgression

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-dostai-b-yehuda» then decide ((words.drop 31).take 2 = ["דוסתאי", "בן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-dostai-b-yehuda» = true ∧
     (words.drop 19).take 8 = ["דיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר"]) ∧
    (followsMale true false = true ∧ followsMale v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-dostai-b-yehuda» = true ∧
     (words.drop 48).take 5 = ["תנא", "כל", "מקום", "דרישא", "לאתויי"]) ∧
    (followsMale v false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OffspringFollowsTheMaleWithoutTransgression
