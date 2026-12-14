import VerifiedTalmud.Catalog
/-! 11a:9–12. The flags mark the word “defiled” written of her, as of the forbidden relatives, and a sota by Torah law. Defilement is written of the sota, so the rule follows her status. Rabbi Shimon spoke of a woman forbidden only by rabbinic law, to whom the rule for the rival wife does not extend. Rabbi Shimon is taken to be Rabbi Shimon ben Yoḥai. -/
namespace Talmud.RivalWifeOfASota
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "צרת", "סוטה", "אסורה"]
def paragraph10 : List String := ["טומאה", "כתיב", "בה", "כעריות"]
def paragraph11 : List String := ["מתיב", "רב", "חסדא", "רבי", "שמעון", "אומר", "ביאתה", "או", "חליצתה", "מאחיו", "של", "ראשון", "פוטרת", "צרתה"]
def paragraph12 : List String := ["[אמר", "לך", "רב]", "אמינא", "לך", "אנא", "סוטה", "דאורייתא", "ואת", "אמרת", "לי", "סוטה", "דרבנן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev rivalForbidden (defilementWritten torahSota : Bool) := defilementWritten && torahSota

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "צרת"]) else
  if p = «rav-chisda» then decide ((words.drop 13).take 2 = ["רב", "חסדא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 3 = ["צרת", "סוטה", "אסורה"]) ∧
    (rivalForbidden true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 10 = ["אמינא", "לך", "אנא", "סוטה", "דאורייתא", "ואת", "אמרת", "לי", "סוטה", "דרבנן"]) ∧
    (rivalForbidden d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RivalWifeOfASota
