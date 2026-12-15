import VerifiedTalmud.Catalog
/-! 71a:13–15. The first flag says the slaughter is fit, the second that the ruling follows Rabbi Shimon. For him, slaughter that is not fit is not slaughter, so it brings no fourfold or fivefold payment. The first flag says the view follows Rabbi Yoḥanan HaSandlar, the second that the animal was slaughtered on Shabbat. Rabbi Yoḥanan HaSandlar forbids such meat, so for him slaughter on Shabbat is not fit. -/
namespace Talmud.SandlarAndUnfitSlaughter
open Catalog

def paragraph13 : List String := ["אמרי", "מאן", "חכמים", "ר\"ש", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]
def paragraph14 : List String := ["אמרי", "בשלמא", "ע\"ז", "ושור", "הנסקל", "שחיטה", "שאינה", "ראויה", "היא", "אלא", "שבת", "שחיטה", "ראויה", "היא", "דתנן", "השוחט", "בשבת", "וביום", "הכפורים", "אע\"פ", "שמתחייב", "בנפשו", "שחיטתו", "כשירה"]
def paragraph15 : List String := ["אמרי", "סבר", "לה", "כרבי", "יוחנן", "הסנדלר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev isSlaughter (fit followsShimon : Bool) : Bool := fit || !followsShimon
abbrev shabbatValid (followsSandlar onShabbat : Bool) : Bool := !(followsSandlar && onShabbat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 38).take 3 = ["כרבי", "יוחנן", "הסנדלר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 5).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (isSlaughter f true = f ∧ isSlaughter f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 36).take 5 = ["סבר", "לה", "כרבי", "יוחנן", "הסנדלר"]) ∧
    (shabbatValid true s = !s ∧ shabbatValid false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SandlarAndUnfitSlaughter
