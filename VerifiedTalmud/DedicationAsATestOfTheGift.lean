import VerifiedTalmud.Catalog
/-! 5:6:1–2. Model the Sages’ test as a necessary condition on a gift in the Bet Horon case. Dedication means the recipient has power to dedicate the property. The implication rules out a defective transfer. Its converse is not assumed. Rabbi Yohanan comments on the learning displayed in the episode. -/
namespace Talmud.DedicationAsATestOfTheGift
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוּדָר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "וְאֵין", "לוֹ", "מַה", "יֹאכַל", "נוֹתְנוֹ", "לְאַחֵר", "מִשֵּׁם", "מַתָּנָה", "וְהַלָּהּ", "מוּתָּר", "בָּהּ.", "מַעֲשֶׂה", "בְּבֵית", "חוֹרוֹן", "בְּאֶחָד", "שֶׁהָיָה", "אָבִיו", "מוּדָּר", "מִמֶּנּוּ", "הֲנָיָיה", "וְהָיָה", "מַשִּׂיא", "אֶת", "בְּנוֹ", "וְאָמַר", "לַחֲבֵירוֹ", "הֲרֵי", "הֶחָצֵר", "וְהַסְּעוֹדָה", "נְתוּנִין", "לָךְ", "בְּמַתָּנָה", "וְהֵן", "בְּפָנֶיךְ", "עַד", "שֶׁיָּבוֹא", "אַבָּא", "וְיֹאכַל", "עִמָּנוּ", "בַּסְּעוּדָה.", "אָמַר", "לוֹ", "אִם", "שֶׁלִּי", "הֵם", "הֲרֵי", "הֵן", "מוּקְדָּשִׁין", "לַשָׁמַיִם.", "אָמַר", "לוֹ", "לֹא", "נָתַתִּי", "לָךְ", "אֶת", "שֶׁלִּי", "שֶׁתַּקְדִּישֵׁם", "לַשָּׁמַיִם.", "אָמַר", "לוֹ", "לֹא", "נָתַתָּה", "לִי", "אֶת", "שֶׁלָּךְ", "אֶלָּא", "שֶׁתְּהֵא", "אַתָּה", "וְאָבִיךָ", "אוֹכְלִים", "וְשׁוֹתִים", "וּמִתְרַצִּין", "זֶה", "לָזֶה", "וִיהֵא", "עָוֹן", "תָּלוּי", "בְּרֹאשִׁי.", "וּכְשֶׁבָּא", "דָבָר", "לִפְנֵי", "חֲכָמִים", "אָמְרוּ", "כָּל", "מַתָּנָה", "שֶׁאֵינָהּ", "שֶׁאִם", "הִקְדִּישָהּ", "אֵינָהּ", "מְקוּדֶּשֶׁת", "אֵינָהּ", "מַתָּנָה."]
def paragraph2 : List String := ["הלכה:", "הַמּוּדָר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "נִיכָּר", "הוּא", "זֶה", "שֶׁהוּא", "תַּלְמִיד", "חָכָם."]

def words : List String := paragraph1 ++ paragraph2
abbrev consistent (gift dedication : Bool) := gift = true → dedication = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 101).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 7 = ["אִם", "שֶׁלִּי", "הֵם", "הֲרֵי", "הֵן", "מוּקְדָּשִׁין", "לַשָׁמַיִם."] ∧
     (words.drop 55).take 7 = ["לֹא", "נָתַתִּי", "לָךְ", "אֶת", "שֶׁלִּי", "שֶׁתַּקְדִּישֵׁם", "לַשָּׁמַיִם."] ∧
     (words.drop 94).take 2 = ["אֵינָהּ", "מַתָּנָה."]) ∧
    (consistent g false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 87).take 9 = ["כָּל", "מַתָּנָה", "שֶׁאֵינָהּ", "שֶׁאִם", "הִקְדִּישָהּ", "אֵינָהּ", "מְקוּדֶּשֶׁת", "אֵינָהּ", "מַתָּנָה."] ∧
     (words.drop 104).take 6 = ["נִיכָּר", "הוּא", "זֶה", "שֶׁהוּא", "תַּלְמִיד", "חָכָם."]) ∧
    (consistent g true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DedicationAsATestOfTheGift
