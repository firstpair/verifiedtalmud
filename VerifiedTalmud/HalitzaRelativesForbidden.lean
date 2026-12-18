import VerifiedTalmud.Catalog
/-! 4:8:1. The flag says whether the woman is her relative. Permitted. -/
namespace Talmud.HalitzaRelativesForbidden
open Catalog

def words : List String := ["משנה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "הוּא", "אָסוּר", "בִּקְרוֹבוֹתֶיהָ", "וְהִיא", "אֲסוּרָה", "בִקְרוֹבָיו.", "הוּא", "אָסוּר", "בְּאִמָּהּ", "וּבְאֵם", "אִמָּהּ", "וּבְאֵם", "אָבִיהָ", "בְּבִתָּהּ", "בְּבַת", "בִּתָּהּ", "וּבְבַת", "בְּנָהּ", "וּבַאֲחוֹתָהּ", "בִּזְמַן", "שֶׁהִיא", "קַיֶימֶת.", "הָאַחִין", "מוּתָּרִין.", "הִיא", "אֲסוּרָה", "בְאַבִיו", "בַּאֲבִי", "אָבִיו", "בִּבְנוֹ", "וּבְבֶן", "בְּנוֹ", "בְּאָחִיו", "וּבְבֶן", "אָחִיו.", "מוּתָּר", "אָדָם", "בִּקְרוֹבַת", "צָרַת", "חֲלוּצָתוֹ", "וְאָסוּר", "בְּצָרַת", "קְרוֹבַת", "חֲלוּצָתוֹ."]

abbrev forbidden3390 (herRelative : Bool) : Bool := herRelative

theorem textualCase  :
    ((words.drop 1).take 5 = ["הַחוֹלֵץ", "לִיבִמְתּוֹ", "הוּא", "אָסוּר", "בִּקְרוֹבוֹתֶיהָ"]) ∧
    (forbidden3390 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 2 = ["הָאַחִין", "מוּתָּרִין."]) ∧
    (forbidden3390 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaRelativesForbidden
