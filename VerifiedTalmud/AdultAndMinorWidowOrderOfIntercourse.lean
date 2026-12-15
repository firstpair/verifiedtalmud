import VerifiedTalmud.Catalog
/-! 13:13:1–2. The flags mark which widow is asked about (adult) and whether the levir first had intercourse with the adult. Intercourse with the adult first completes her levirate marriage, so she is not disabled; the minor, whose tie was weaker, is disabled. The Halakhah explains that once the levir had intercourse with the adult, the minor is disabled even if the adult dies afterward. With the minor first, the adult is the one disabled. -/
namespace Talmud.AdultAndMinorWidowOrderOfIntercourse
open Catalog

def paragraph1 : List String := ["משנה:", "גְּדוֹלָה", "וּקְטַנָּה", "בָּא", "הַיָּבָם", "עַל", "הַגְּדוֹלָה", "וְחָזַר", "וּבָא", "עַל", "הַקְּטַנָּה.", "אוֹ", "שֶׁבָּא", "אָחִיו", "עַל", "הַקְּטַנָּה", "לֹא", "פָסַל", "אֶת", "הַגְּדוֹלָה.", "בָּא", "הַיָּבָם", "עַל", "הַקְּטַנָּה", "וְחָזַר", "וּבָא", "עַל", "הַגְּדוֹלָה", "אוֹ", "שֶׁבָּא", "אָחִיו", "עַל", "הַגְּדוֹלָה", "פָּסַל", "אֶת", "הַקְּטַנָּה.", "רִבִּי", "לָעְזָר", "אוֹמֵר", "מְלַמְּדִין", "אֶת", "הַקְּטַנָּה", "שֶׁתְּמָאֵן", "בּוֹ."]
def paragraph2 : List String := ["הלכה:", "גְּדוֹלָה", "וּקְטַנָּה.", "בָּא", "הַיָּבָם", "כול׳.", "אֲפִילוּ", "לֹא", "בָא", "עַל", "הַגְּדוֹלָה", "פּוֹסֵל", "אֶת", "הַקְּטַנָּה.", "שֶׁאִילּוּ", "לֹא", "בָא", "עַל", "הַגְּדוֹלָה", "וָמֵתָה", "הָיָה", "מוּתָּר", "בַּקְּטַנָּה.", "וְעַכְשָׁיו", "שֶׁבָּא", "עָלֶיהָ", "אֲפִילוּ", "מֵתָה", "פָּסַל", "אֶת", "הַקְּטַנָּה."]

def words : List String := paragraph1 ++ paragraph2
abbrev disabled (adult adultFirst : Bool) : Bool := (adult && !adultFirst) || (!adult && adultFirst)

theorem textualCase (a : Bool) :
    ((words.drop 3).take 7 = ["בָּא", "הַיָּבָם", "עַל", "הַגְּדוֹלָה", "וְחָזַר", "וּבָא", "עַל"]) ∧
    (disabled a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    ((words.drop 67).take 7 = ["וְעַכְשָׁיו", "שֶׁבָּא", "עָלֶיהָ", "אֲפִילוּ", "מֵתָה", "פָּסַל", "אֶת"]) ∧
    (disabled m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AdultAndMinorWidowOrderOfIntercourse
