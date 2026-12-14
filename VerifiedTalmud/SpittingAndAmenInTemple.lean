import VerifiedTalmud.Catalog
/-! 9:5:14–15. Rank acts by disrespect and suppose spitting ranks at least as high as the act already forbidden. One formula replaces one response. The count ignores how often it was said. -/
namespace Talmud.SpittingAndAmenInTemple
open Catalog

def paragraph14 : List String := ["לֹא", "יַעֲשֶׂנּוּ", "קַפַּנְדָּרִיָּא.", "וּרְקִיקָה", "מִקַּל", "וָחוֹמֶר.", "מַה", "אִם", "נְעִילָה", "שֶׁהִיא", "שֶׁל", "כָּבוֹד", "אַתְּ", "אוֹמֵר", "אָסוּר.", "רְקִיקָה", "שֶׁהִיא", "שֶׁל", "בִּיזָּיוֹן", "לֹא", "כָּל", "שֶׁכֵּן."]
def paragraph15 : List String := ["תַּנִּי", "לֹא", "הָיוּ", "עוֹנִין", "אָמֵן", "בְּבֵית", "הַמִּקְדָּשׁ.", "מַה", "הָיוּ", "אוֹמְרִים", "בָּרוּךְ", "שֵׁם", "כְּבוֹד", "מַלְכוּתוֹ", "לְעוֹלָם", "וָעֶד.", "מְנַיִין", "שֶׁלֹּא", "הָיוּ", "עוֹנִין", "אָמֵן", "בַּמִּקְדָּשׁ", "תַּלְמוּד", "לוֹמַר", "קוּמוּ", "בָּרְכוּ", "אֶת", "יי", "וְגוֹמֵר.", "מְנַיִן", "עַל", "כָּל", "בְּרָכָה", "וּבְרָכָה", "תַּלְמוּד", "לוֹמַר", "וּמְרוֹמָם", "עַל", "כָּל", "בְּרָכָה", "וּתְהִילָּה."]

def words : List String := paragraph14 ++ paragraph15
def forbidden (limit disrespect : Nat) := limit ≤ disrespect

theorem textualCase (l a s : Nat) :
    ((words.drop 15).take 7 = ["רְקִיקָה", "שֶׁהִיא", "שֶׁל", "בִּיזָּיוֹן", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    (forbidden l a → a ≤ s → forbidden l s) := by
  refine ⟨by decide, ?_⟩
  unfold forbidden
  omega

theorem consequence (n : Nat) :
    ((words.drop 23).take 6 = ["לֹא", "הָיוּ", "עוֹנִין", "אָמֵן", "בְּבֵית", "הַמִּקְדָּשׁ."] ∧
     (words.drop 32).take 6 = ["בָּרוּךְ", "שֵׁם", "כְּבוֹד", "מַלְכוּתוֹ", "לְעוֹלָם", "וָעֶד."]) ∧
    (n = 1 → n + 0 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SpittingAndAmenInTemple
