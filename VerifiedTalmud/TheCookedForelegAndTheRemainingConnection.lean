import VerifiedTalmud.Catalog
/-! 6:9:4. Normalize the stated barley width to one unit. Partial means something was cut away while a positive connection remains. Use integral units of the indicated width. The concluding absorption question remains open. -/
namespace Talmud.TheCookedForelegAndTheRemainingConnection
open Catalog

def words : List String := ["כְּתִיב", "וְלָקַח", "הַכֹּהֵן", "אֶת", "הַזְּרוֹעַ", "בְּשֵׁלָה", "מִן", "הָאַיִל.", "אִי", "בְּשֵׁילָה", "יָכוֹל", "בִּפְנֵי", "עַצְמָהּ.", "תַּלְמוּד", "לוֹמַר", "מִן", "הָאַיִל.", "הָא", "כֵּיצַד.", "חוֹתְכָהּ", "עַד", "שֶׁהוּא", "מַנִּיחַ", "בָּהּ", "כִּשְׂעוֹרָה.", "וְלֹא", "הַקּוֹדֶשׁ", "בּוֹלֵעַ", "מִן", "הַחוֹל", "וְלֹא", "הַחוֹל", "בּוֹלֵעַ", "מִן", "הַקּוֹדֶשׁ."]

abbrev joined1129 (width : Nat) := 0 < width
abbrev partly1129 (whole left : Nat) := left < whole ∧ joined1129 left

theorem textualCase (w : Nat) :
    ((words.drop 8).take 9 = ["אִי", "בְּשֵׁילָה", "יָכוֹל", "בִּפְנֵי", "עַצְמָהּ.", "תַּלְמוּד", "לוֹמַר", "מִן", "הָאַיִל."] ∧
     (words.drop 19).take 6 = ["חוֹתְכָהּ", "עַד", "שֶׁהוּא", "מַנִּיחַ", "בָּהּ", "כִּשְׂעוֹרָה."]) ∧
    (partly1129 w 1 ↔ 1 < w) := by
  refine ⟨by decide, ?_⟩
  unfold partly1129 joined1129
  omega

theorem consequence (w : Nat) :
    ((words.drop 19).take 6 = ["חוֹתְכָהּ", "עַד", "שֶׁהוּא", "מַנִּיחַ", "בָּהּ", "כִּשְׂעוֹרָה."]) ∧
    (joined1129 w ∧ ¬ joined1129 (w-1) ↔ w = 1) := by
  refine ⟨by decide, ?_⟩
  unfold joined1129
  omega

end Talmud.TheCookedForelegAndTheRemainingConnection
