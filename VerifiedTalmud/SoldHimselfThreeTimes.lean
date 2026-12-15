import VerifiedTalmud.Catalog
/-! 46b:17. The first flag says he sold himself three times, the second that he belongs to people who do so habitually. Rabbi Abba quoted his teacher (Rav Huna, unnamed in this paragraph) that only one who sold himself a third time is not redeemed. Same flags. Rav Huna answered that these people do it habitually, which counts as selling oneself repeatedly. -/
namespace Talmud.SoldHimselfThreeTimes
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אבא", "לימדתני", "רבינו", "והוא", "שמכר", "ושנה", "ושילש", "אמר", "ליה", "הני", "מרגל", "רגילי", "דעבדי", "הכי"]

abbrev notRedeemed (soldThrice habitual : Bool) : Bool := soldThrice || habitual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 4 = ["והוא", "שמכר", "ושנה", "ושילש"]) ∧
    (notRedeemed t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 12).take 5 = ["הני", "מרגל", "רגילי", "דעבדי", "הכי"]) ∧
    (notRedeemed s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoldHimselfThreeTimes
