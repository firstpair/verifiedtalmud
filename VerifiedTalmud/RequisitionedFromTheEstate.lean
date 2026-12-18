import VerifiedTalmud.Catalog
/-! 9:4:1. The flag says whether it was a requisition rather than illness. His own expense. -/
namespace Talmud.RequisitionedFromTheEstate
open Catalog

def words : List String := ["משנה:", "הָאַחִין", "הַשּׁוּתָפִין", "שֶׁנָּפַל", "אֶחָד", "מֵהֶן", "לָאוּמָנוּת", "נָפַל", "לָאֶמְצַע.", "חָלָה", "וְנִתְרַפָּא", "נִתְרַפָּא", "מִשֶׁל", "עַצְמוֹ.", "הָאַחִין", "שֶׁעָשׂוּ", "מִקְצָתָן", "שׁוּשְׁבִּינוּת", "בְּחַיֵּי", "הָאָב", "חָזְרָה", "הַשּׁוּשְׁבִּינוּת", "חָזְרָה", "לָאֶמְצַע", "שֶׁהַשּׁוּשְׁבִּינוּת", "נִגְבֵּית", "בְּבֵית", "דִּין.", "אֲבָל", "שִׁילַּח", "לוֹ", "חֲבֵירוֹ", "כַדֵּי", "יַיִן", "וְכַדֵּי", "שֶׁמֶן", "אֵינָן", "נִגְבִּין", "מִפְּנֵי", "שֶׁהִיא", "גְּמִילוּת", "חֲסָדִים."]

abbrev common3131 (requisitioned : Bool) : Bool := requisitioned

theorem textualCase  :
    ((words.drop 1).take 8 = ["הָאַחִין", "הַשּׁוּתָפִין", "שֶׁנָּפַל", "אֶחָד", "מֵהֶן", "לָאוּמָנוּת", "נָפַל", "לָאֶמְצַע."]) ∧
    (common3131 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["חָלָה", "וְנִתְרַפָּא", "נִתְרַפָּא", "מִשֶׁל", "עַצְמוֹ."]) ∧
    (common3131 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RequisitionedFromTheEstate
