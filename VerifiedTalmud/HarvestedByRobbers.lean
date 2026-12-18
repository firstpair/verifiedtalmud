import VerifiedTalmud.Catalog
/-! 2:5:1. The flag says whether the owner harvested. From what he harvested. -/
namespace Talmud.HarvestedByRobbers
open Catalog

def words : List String := ["משנה:", "שָׂדֶה", "שֶׁקְּצָרוּהָ", "גוֹיִם", "שֶׁקְּצָרוּהָ", "לִיסְטִים.", "קִרְסְמוּהָ", "נְמָלִין", "שִׁבַּרְתָּהּ", "הָרוּחַ", "אוֹ", "בְהֵמָה", "פְטוּרָה.", "קָצַר", "חֶצְיָיהּ", "וְקָצְרוּ", "לִיסְטִים", "חֶצְיָיהּ", "פְּטוּרָה", "שֶׁחוֹבַת", "הַקָּצִיר", "בְּקָמָה.", "קָצְרוּ", "לִיסְטִים", "חֶצְיָיהּ", "וְקָצַר", "חֶצְיָיהּ", "נוֹתֵן", "פֵּיאָה", "מִמָּה", "שֶׁקָּצַר.", "קָצַר", "חֶצְיָיהּ", "וּמָכַר", "חֶצְיָיהּ", "הַלּוֹקֵחַ", "נוֹתֵן", "פֵּיאָה", "לַכֹּל.", "קָצַר", "חֶצְיָיהּ", "וְהִקְדִּישׁ", "חֶצְיָיהּ", "הַפּוֹדֶה", "מִיַּד", "הַגִּזְבָּר", "הוּא", "נוֹתֵן", "פֵּיאָה", "לַכֹּל."]

abbrev peah3388 (ownerHarvested : Bool) : Bool := ownerHarvested

theorem textualCase  :
    ((words.drop 1).take 5 = ["שָׂדֶה", "שֶׁקְּצָרוּהָ", "גוֹיִם", "שֶׁקְּצָרוּהָ", "לִיסְטִים."]) ∧
    (peah3388 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 9 = ["קָצְרוּ", "לִיסְטִים", "חֶצְיָיהּ", "וְקָצַר", "חֶצְיָיהּ", "נוֹתֵן", "פֵּיאָה", "מִמָּה", "שֶׁקָּצַר."]) ∧
    (peah3388 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarvestedByRobbers
