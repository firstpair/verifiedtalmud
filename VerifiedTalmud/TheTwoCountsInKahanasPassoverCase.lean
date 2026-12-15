import VerifiedTalmud.Catalog
/-! 79b:16. Model Rav Kahana’s example with pure women filling the deficit. The text does not distinguish the numbered namesakes. Under the stated obligation rule count the women for the first and omit them from the mandatory second count. Compare numbers of men in each group. -/
namespace Talmud.TheTwoCountsInKahanasPassoverCase
open Catalog

def words : List String := ["ולרב", "כהנא", "דאמר", "פלגא", "נמי", "עבדי", "בשני", "הכי", "מתריץ", "לה", "כגון", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "ונשים", "משלימות", "לטהורין", "וקסבר", "נשים", "בראשון", "חובה", "ובשני", "רשות"]

abbrev countedPure (men women : Nat) := men + women

theorem textualCase (p w i : Nat) :
    ((words.drop 13).take 7 = ["מחצה", "טהורין", "ומחצה", "טמאין", "ונשים", "משלימות", "לטהורין"]) ∧
    (countedPure p w = i → w = i - p) := by
  refine ⟨by decide, ?_⟩
  unfold countedPure; omega

theorem consequence (p w i : Nat) :
    ((words.drop 21).take 5 = ["נשים", "בראשון", "חובה", "ובשני", "רשות"]) ∧
    (countedPure p w = i → (p < i ↔ 0 < w)) := by
  refine ⟨by decide, ?_⟩
  unfold countedPure; omega

end Talmud.TheTwoCountsInKahanasPassoverCase
