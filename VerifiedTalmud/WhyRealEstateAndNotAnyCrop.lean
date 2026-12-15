import VerifiedTalmud.Catalog
/-! 3:7:3. The question assumes that any standing crop is subject to peah. The questioner, Rebbi Mana, is left unnamed because the catalog has two identical entries. Because the same clause teaches first fruits, it is phrased as real estate. -/
namespace Talmud.WhyRealEstateAndNotAnyCrop
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "בְּעֵי", "וְלֵיתְנָן", "אֲמַר", "קָמָה", "כָּל", "שֶׁהִיא", "חַיֶיבֶת", "בְּפֵיאָה", "אֶלָּא", "בְּגִין", "דְּתַנָּא", "בִּיכּוּרִים", "תַּנָּא", "קַרְקַע."]

abbrev peahDue (standingCrop : Bool) : Bool := standingCrop
abbrev saysLand (alsoFirstFruits : Bool) : Bool := alsoFirstFruits

theorem textualCase  :
    ((words.drop 3).take 7 = ["וְלֵיתְנָן", "אֲמַר", "קָמָה", "כָּל", "שֶׁהִיא", "חַיֶיבֶת", "בְּפֵיאָה"]) ∧
    (peahDue true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["אֶלָּא", "בְּגִין", "דְּתַנָּא", "בִּיכּוּרִים", "תַּנָּא"]) ∧
    (saysLand true = true ∧ saysLand false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyRealEstateAndNotAnyCrop
