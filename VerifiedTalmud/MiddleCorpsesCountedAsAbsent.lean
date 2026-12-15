import VerifiedTalmud.Catalog
/-! 102a:2–3. The Rabbis give a burial chamber four by six cubits, Rabbi Shimon six by eight; the function returns the chamber length in the view of a Sage, and only Rabbi Shimon’s eight reaches the mishna’s upper bound. Rabbi Shimon of the mishna and baraita is taken to be Rabbi Shimon bar Yoḥai. In Rabbi Shimon’s name he says the middle corpses are viewed as absent and the outer ones combine to four to eight cubits. With three corpses separated by gaps a and b, each under four cubits, the counted distance is the outer span a + b; when it reaches four it stays within eight. -/
namespace Talmud.MiddleCorpsesCountedAsAbsent
open Catalog

def paragraph2 : List String := ["אמר", "מר", "מארבע", "ועד", "שמונה", "מני", "אי", "רבנן", "הא", "אמרי", "ד'", "אמות", "על", "שש", "אי", "ר'", "שמעון", "הא", "אמר", "שש", "על", "שמונה"]
def paragraph3 : List String := ["לעולם", "ר'", "שמעון", "היא", "והאי", "תנא", "הוא", "דתניא", "מצאן", "רצופין", "ואין", "ביניהן", "מד'", "אמות", "עד", "ח'", "יש", "להן", "תפוסה", "ואין", "להן", "שכונת", "קברות", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "ר'", "שמעון", "רואין", "את", "האמצעיים", "כאילו", "אינן", "והשאר", "מצטרפין", "מד'", "אמות", "ועד", "ח'"]

def words : List String := paragraph2 ++ paragraph3
abbrev chamberLength (sage : Person) : Nat := if sage = «shimon-bar-yochai» then 8 else 6
abbrev outerSpan (a b : Nat) : Nat := a + b

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 3 = ["ר'", "שמעון", "היא"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 45).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 17).take 5 = ["הא", "אמר", "שש", "על", "שמונה"]) ∧
    (chamberLength «shimon-bar-yochai» = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 53).take 5 = ["רואין", "את", "האמצעיים", "כאילו", "אינן"]) ∧
    (a < 4 → b < 4 → 4 ≤ outerSpan a b → 4 ≤ outerSpan a b ∧ outerSpan a b ≤ 8) := by
  refine ⟨by decide, ?_⟩
  unfold outerSpan
  omega

end Talmud.MiddleCorpsesCountedAsAbsent
