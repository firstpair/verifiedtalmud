import VerifiedTalmud.Catalog
/-! 9:2:1–2. The first flag says any heave seed was sown; the second that the seed does not disintegrate in the ground. Even one heave measure among a hundred forbids the growths of produce whose seed persists. Rabbi Yehuda, who counts garlic with barley, is taken as Rabbi Yehuda bar Ilai. Ṭevel, First Tithe and dema‘ are mostly profane; aftergrowth of the Sabbatical, heave from abroad and First Fruits are rare. Either reason suffices. -/
namespace Talmud.GrowthsOfHeaveAndTevel
open Catalog

def paragraph1 : List String := ["משנה:", "גִּידּוּלֵי", "תְרוּמָה", "תְרוּמָה.", "וְגִּידּוּלֵי", "גִידּוּלִין", "חוּלִין.", "אֲבָל", "הַטֵּבֵל", "וּמַעֲשֵׂר", "רִאשׁוֹן", "וּסְפִיחֵי", "שְׁבִיעִית", "וּתְרוּמַת", "חוּצָה", "לָאָרֶץ", "וְהַמְּדוּמָּע", "וְהַבִּיכּוּרִים", "גִּידוּלֵיהֶן", "חוּלִין.", "גִּידוּלֵי", "הֶקְדֵּשׁ", "וּמַעֲשֵׂר", "שֵׁנִי", "חוּלִין", "וּפוֹדֶה", "אוֹתָן", "בִּזְמַן", "זַרְעָם.", "מֵאָה", "לַגֵּינָה", "שֶׁל", "תְּרוּמָה", "וְאַחַת", "שֶׁל", "חוּלִין", "כּוּלָּן", "מוּתָּרִין", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה", "אֲבָל", "בְּדָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה", "אֲפִילוּ", "מֵאָה", "שֶׁל", "חוּלִין", "וְאַחַת", "שֶׁל", "תְּרוּמָה", "כּוּלָּן", "אֲסוּרִין.", "הַטֵּבֵל", "גִּידּוּלָיו", "מוּתָּרִין", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה", "אֲבָל", "בְּדָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה", "גִּידּוּלֵי", "גִידּוּלִין", "אֲסוּרִין.", "אֵי", "זֶהוּ", "דָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה", "כְּגוֹן", "הַלּוּף", "הַשּׁוּם", "וְהַבְּצָלִים", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "הַשּׁוּם", "כִּשְׂעוֹרִים."]
def paragraph2 : List String := ["הלכה:", "וְתַנֵּי", "עֲלָהּ", "בְּמַה", "דְּבָרִים", "אֲמוּרִים.", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה.", "אֲבָל", "בְּדָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה", "גִּידּוּלֵי", "גִידּוּלִין", "אֲסוּרִין.", "אֲבָל", "הַטֵּבֵל", "שֶׁרוּבּוֹ", "חוּלִין.", "וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁרוּבּוֹ", "חוּלִין.", "וּסְפִיחִי", "שְׁבִיעִית", "שֶׁאֵין", "מְצוּיִין", "וּתְרוּמַת", "חוּצָה", "לָאָרֶץ", "שֶׁאֵינָהּ", "מְצוּיָה.", "וְהַמְּדוּמָּע", "שֶׁרוּבּוֹ", "חוּלִין.", "וְהַבִּיכּוּרִים", "שֶׁאֵין", "מְצוּיִין."]

def words : List String := paragraph1 ++ paragraph2
abbrev mixForbidden (anyHeaveSeed seedPersists : Bool) := anyHeaveSeed && seedPersists
abbrev growthsProfane (mostlyProfane rare : Bool) := mostlyProfane || rare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 79).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "הַשּׁוּם"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 12 = ["מֵאָה", "לַגֵּינָה", "שֶׁל", "תְּרוּמָה", "וְאַחַת", "שֶׁל", "חוּלִין", "כּוּלָּן", "מוּתָּרִין", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה"]) ∧
    (mixForbidden h false = false ∧ mixForbidden true p = p) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (m r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 101).take 4 = ["אֲבָל", "הַטֵּבֵל", "שֶׁרוּבּוֹ", "חוּלִין."]) ∧
    (growthsProfane true r = true ∧ growthsProfane m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.GrowthsOfHeaveAndTevel
