import VerifiedTalmud.Catalog
/-! 2:4:1–2. The first flag marks that it falls on Friday; here it is false. The House of Hillel say that its own day is its day of slaughter. The flag selects the view of the House of Shammai. -/
namespace Talmud.SlaughterDayAfterShavuot
open Catalog

def paragraph1 : List String := ["משנה:", "עֲצֶרֶת", "שֶׁחָלָה", "לִהְיוֹת", "עֶרֶב", "שַׁבָּת", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "יוֹם", "טְבוֹחַ", "לְאַחַר", "שַׁבָּת.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵין", "לָהֶן", "יוֹם", "טְבוֹחַ", "וּמוֹדִין", "שֶׁאִם", "חָלָה", "לִהְיוֹת", "בַּשַׁבָּת", "שֶׁיּוֹם", "טְבוֹחַ", "לְאַחַר", "שַׁבָּת", "וְאֵין", "כֹּהֵן", "גָּדוֹל", "מִתְלַבֵּשׁ", "בְּכֵלָיו", "וּמוּתָּרִין", "בִּסְפֵּד", "וּבְתַעֲנִית", "שֶׁלֹּא", "לְקַיֵים", "דִּבְרֵי", "הָאוֹמְרִין", "עֲצֶרֶת", "לְאַחַר", "שַׁבָּת:"]
def paragraph2 : List String := ["הלכה:", "עֲצֶרֶת", "שֶׁחָלָה", "לִהְיוֹת", "עֶרֶב", "שַׁבָּת.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים.", "יוֹם", "טְבוֹחַ", "שֶׁלָּהּ", "לְאַחַר", "שַׁבָּת.", "בֵּית", "הִלֵּל", "אוֹמְרִים.", "אֵין", "לָהּ", "יוֹם", "טְבוֹחַ.", "אֶלָּא", "יוֹמָהּ", "הוּא", "טְבוּחָהּ.", "הָא", "בֵית", "שַׁמַּי", "אוֹמְרִים.", "יוֹם", "טְבוֹחַ", "שֶׁלָּהּ", "אַחַר", "שַׁבָּת.", "[וְאֵין]", "כֹּהֵן", "גָּדוֹל", "מִתְלַבֵּשׁ", "בְּכֵלָיו.", "(קוֹל)", "[מִקַּל]", "וָחוֹמֶר.", "מָה", "אִם", "בְּשָׁעָה", "שֶׁיֵּשׁ", "שָׁם", "שְׁלָמִים", "וְעוֹלוֹת", "כְּדִבְרֵי", "בֵית", "הִלֵּל", "אֵין", "כֹּהֵן", "גָּדוֹל", "מִתְלַבֵּשׁ", "בְּכֵלָיו.", "בְּשָׁעָה", "שֶׁאֵין", "שְׁלָמִים", "וְעוֹלוֹת", "כְּדִבְרֵי", "בֵית", "שַׁמַּי", "לֹא", "כָל", "שֶׁכֵּן."]

def words : List String := paragraph1 ++ paragraph2
abbrev slaughterDayAfterShabbat (fallsOnFriday shammaiView : Bool) := !fallsOnFriday || shammaiView

theorem textualCase (v : Bool) :
    ((words.drop 20).take 9 = ["וּמוֹדִין", "שֶׁאִם", "חָלָה", "לִהְיוֹת", "בַּשַׁבָּת", "שֶׁיּוֹם", "טְבוֹחַ", "לְאַחַר", "שַׁבָּת"]) ∧
    (slaughterDayAfterShabbat false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 61).take 4 = ["אֵין", "לָהּ", "יוֹם", "טְבוֹחַ."] ∧
     (words.drop 65).take 4 = ["אֶלָּא", "יוֹמָהּ", "הוּא", "טְבוּחָהּ."]) ∧
    (slaughterDayAfterShabbat true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SlaughterDayAfterShavuot
