import VerifiedTalmud.Catalog
/-! 6:1:15. The temporal marker leads the quoted sequence and the verb for roasting follows departure. The closing gloss specifies lowering into the oven, distinguishing that step from the roasting already described after dark. -/
namespace Talmud.RoastingAfterDarkAndTheOvenGloss
open Catalog

def words : List String := ["אֲבָל", "צְלִיָיתוֹ", "וַהֲדָחַת", "קְרָבָיו", "אֵינָן", "דּוֹחִין.", "תַּנִּינְָן.", "חָשֵׁיכָה.", "יָצְאוּ", "וְצָלוּ", "אֶת", "פִּסְחֵיהֶן.", "וְאַתְּ", "אָמַר", "הָכֵין.", "לְשִׁילְשׁוּלוֹ", "לַתַּנּוּר."]

abbrev cited409 := (words.drop 7).take 5

theorem textualCase  :
    ((words.drop 7).take 5 = ["חָשֵׁיכָה.", "יָצְאוּ", "וְצָלוּ", "אֶת", "פִּסְחֵיהֶן."]) ∧
    (cited409.take 3 = ["חָשֵׁיכָה.","יָצְאוּ","וְצָלוּ"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["וְאַתְּ", "אָמַר", "הָכֵין.", "לְשִׁילְשׁוּלוֹ", "לַתַּנּוּר."]) ∧
    (words.drop 15 = ["לְשִׁילְשׁוּלוֹ","לַתַּנּוּר."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoastingAfterDarkAndTheOvenGloss
