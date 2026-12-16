import VerifiedTalmud.Catalog
/-! 3:4:8. Use a strict deadline in the narrative. The plan must fit the extra task into the remaining time. No particular duration is assumed. The example criticizes postponing rescue. Compare starting immediately with waiting until the earlier task ends, without assuming rescue would have succeeded. -/
namespace Talmud.DelayInTheRiverExample
open Catalog

def words : List String := ["אֵי", "זֶהוּ", "חָסִיד", "שׁוֹטֶה.", "רָאָה", "תִינּוֹק", "מְבַעְבֵּעַ", "בַּנָּהָר.", "אָמַר.", "לִכְשֶׁאַחֲלוֹץ", "תְּפִילַּיי", "אַצִּילֶּינּוּ.", "עִם", "כְּשֶׁהוּא", "חוֹלֵץ", "תְּפִילָּיו", "הוֹצִיא", "זֶה", "אֶת", "נַפְשׁוֹ.", "רָאָה", "תְּאֵינָה", "בִּכּוּרָה.", "אָמַר.", "בְּמִי", "שֶׁאֶפְגַּע", "בּוֹ", "תְּחִילָּה", "אֶתְּנֶנָּה", "לוֹ.", "רָאָה", "נַעֲרָה", "מְאוֹרָסָה.", "וְהָיָה", "רָץ", "אַחֲרֶיהָ.", "הָדָא", "הִיא", "דְתַנִּינָן.", "הָרוֹדֵף", "אַחַר", "חֲבֵירוֹ", "לֲהוֹרְגוֹ.", "אַחַר", "הַזָּכוֹר.", "אַחַר", "נַעֲרָה", "מְאוֹרָסָה."]

abbrev inTime433 (start delay deadline : Nat) := start + delay < deadline

theorem textualCase (s d t : Nat) :
    ((words.drop 9).take 3 = ["לִכְשֶׁאַחֲלוֹץ", "תְּפִילַּיי", "אַצִּילֶּינּוּ."]) ∧
    (inTime433 s d t ↔ s < t ∧ d < t-s) := by
  refine ⟨by decide, ?_⟩
  unfold inTime433
  omega

theorem consequence (s d t : Nat) :
    ((words.drop 12).take 8 = ["עִם", "כְּשֶׁהוּא", "חוֹלֵץ", "תְּפִילָּיו", "הוֹצִיא", "זֶה", "אֶת", "נַפְשׁוֹ."]) ∧
    (inTime433 s 0 t ∧ ¬ inTime433 s d t ↔ s < t ∧ t ≤ s+d) := by
  refine ⟨by decide, ?_⟩
  unfold inTime433
  omega

end Talmud.DelayInTheRiverExample
