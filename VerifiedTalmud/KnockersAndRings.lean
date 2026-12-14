import VerifiedTalmud.Catalog
/-! 5:5:15–17. The flags record Israel in distress and the nations at ease. A pair has two members. -/
namespace Talmud.KnockersAndRings
open Catalog

def paragraph15 : List String := ["אֶת", "הַמְּעוֹרְרִין.", "אוֹתָן", "שֶׁהָיוּ", "אוֹמְרִים", "עוּרָה", "לָמָּה", "תִישַׁן", "יי", "הָקִיצָה", "אַל", "תִּזְנַח", "לָנֶצַח.", "וְכִי", "יֵשׁ", "שֵׁינָה", "לִפְנֵי", "הַמָּקוֹם.", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "הִנֵּה", "לֹא", "יָנוּם", "וְלֹא", "יִישָׁן", "שׁוֹמֵר", "יִשְׂרָאֵל.", "וּמָה", "תַלְמוּד", "לוֹמַר", "וַיִּקַץ", "כְּיָשֵׁן", "יי", "אֶלָּא", "כִבְיָכוֹל", "כְּאִלּוּ", "לְפָנָיו", "שֵׁינָה", "בְּשָׁעָה", "שֶׁיִּשְׂרָאֵל", "בְּצָרָה", "וְאוּמּוֹת", "הָעוֹלָם", "בִּרְוָוחָה.", "וְכֵן", "הוּא", "אוֹמֵר", "וּבְהַמְּרוֹתָם", "תָלַן", "עֵינִי."]
def paragraph16 : List String := ["אֶת", "הַנּוֹקְפִים.", "אוֹתָן", "שֶׁהָיוּ", "מַכִּין", "עַל", "גַּבֵּי", "הָעֶגֶל", "בֵּין", "קַרְנָיו.", "אָמַר", "לָהֶן", "יוֹחָנָן", "כֹּהֶן", "גָּדוֹל", "עַד", "מָתַי", "אַתֶּם", "מַאֲכִילִין", "אֶת", "הַמִּזְבֵּחַ", "טְרֵיפוֹת.", "וְעָמַד", "וְעָשָׂה", "לָהֶן", "טַבָּעוֹת.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה", "טַבָּעוֹת", "עָשָׂה", "לָהֶן", "טַבָּעוֹת", "רְחָבוֹת", "מִלְּמַטָּן", "וְצָרוֹת", "מִלְּמַעֲלָן."]
def paragraph17 : List String := ["עַד", "יָמָיו", "הָיָה", "פַּטִּישׁ", "מַכֶּה", "בִירוּשָׁלֵם", "עַד", "תְּחִילַּת", "יָמָיו.", "וּבְיָמָיו", "אֵין", "אָדָם", "צָרִיךְ", "לִשְׁאוֹל", "עַל", "דְמַיי", "שֶׁהֶעֱמִיד", "זוּגוֹת."]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev wakeCry (israelDistress nationsEase : Bool) := israelDistress && nationsEase

def inPassage (p : Person) : Bool :=
  if p = «yochanan-the-high-priest» then decide ((words.drop 63).take 3 = ["יוֹחָנָן", "כֹּהֶן", "גָּדוֹל"]) else
  false

theorem textualCase (i n : Bool) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 39).take 6 = ["בְּשָׁעָה", "שֶׁיִּשְׂרָאֵל", "בְּצָרָה", "וְאוּמּוֹת", "הָעוֹלָם", "בִּרְוָוחָה."]) ∧
    (wakeCry i n = true ↔ i = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (m k : Nat) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 73).take 4 = ["וְעָמַד", "וְעָשָׂה", "לָהֶן", "טַבָּעוֹת."] ∧
     (words.drop 106).take 2 = ["שֶׁהֶעֱמִיד", "זוּגוֹת."]) ∧
    (m = 2 * k → k = 1 → m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KnockersAndRings
