import VerifiedTalmud.Catalog
/-! 26b:5–8. The first flag marks a blemish already present, the second that a Sage examined it before the Festival; without the examination the animal is not prepared. Rav Oshaya (רב אושעיא) is left unnamed, since his identity with a catalog entry is not settled; Adda bar Ukhmei, whose version is rejected, has no catalog entry. The blemish was visible (first flag) but not shown to a Sage before the Festival (second flag); even so the mishna says it is not prepared. Rabbi Shimon of the mishna is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.FirstbornBlemishNotShownBeforeTheFestival
open Catalog

def paragraph5 : List String := ["והא", "כי", "אתא", "רב", "אושעיא", "אתא", "ואייתי", "מתניתא", "בידיה", "בין", "שנולד", "בו", "מום", "מערב", "י\"ט", "ובין", "שנולד", "בו", "מום", "בי\"ט", "חכמים", "אומרים", "אין", "זה", "מן", "המוכן"]
def paragraph6 : List String := ["ואלא", "קשיא", "הך", "ההיא", "אדא", "בר", "אוכמי", "היא", "דמשבש", "ותני"]
def paragraph7 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מתני'", "נמי", "דייקא", "דקתני", "ר'", "שמעון", "אומר", "כל", "שאין", "מומו", "ניכר", "מערב", "י\"ט", "אין", "זה", "מן", "המוכן", "מאי", "אין", "מומו", "ניכר", "אילימא", "שאין", "מומו", "ניכר", "כלל", "פשיטא", "צריכא", "למימר"]
def paragraph8 : List String := ["אלא", "דלא", "אתחזי", "לחכם", "מערב", "י\"ט", "אם", "מום", "קבוע", "אם", "מום", "עובר", "קתני", "מיהת", "אין", "זה", "מן", "המוכן", "שמע", "מינה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev prepared (blemishSeen shownToSage : Bool) := blemishSeen && shownToSage

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 36).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 6 = ["חכמים", "אומרים", "אין", "זה", "מן", "המוכן"]) ∧
    (prepared b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 70).take 4 = ["אלא", "דלא", "אתחזי", "לחכם"]) ∧
    (prepared true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstbornBlemishNotShownBeforeTheFestival
