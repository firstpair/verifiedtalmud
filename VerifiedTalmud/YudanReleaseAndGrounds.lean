import VerifiedTalmud.Catalog
/-! 1:1:20. In Rabbi Yudan’s question the initial distinction turns on the woman’s identity. For both sets of brothers only the co-wife entails liability. For the woman released by ḥalitzah, compare the initial exemption with the response. Only the deceased brother’s marriage supplies liability in the response. -/
namespace Talmud.YudanReleaseAndGrounds
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "בְּעָא.", "כְּמַה", "דְּאָמַר.", "בֵּין", "הוּא", "בֵין", "אַחִין", "אֵין", "חַיָיבִין", "עַל", "הַחֲלוּצָה", "אֲבָל", "חַיָיבִין", "עַל", "הַצָּרָה.", "נִיחָא", "הוּא", "אֵינוֹ", "חַיָיב", "עַל", "הַחֲלוּצָה.", "שֶׁכְּבָר", "נִרְאֶה", "לִפְטוֹר", "בָּהּ.", "וְחַיָיב", "עַל", "הַצָּרָה.", "שֶׁלֹּא", "נִרְאֶה", "לִפְטוֹר", "בָּהּ.", "אַחִין", "מַה", "בֵּין", "חֲלוּצָה", "אֶצְלוֹ", "מַה", "בֵּין", "צָרָה", "אֶצְלוֹ.", "חָזַר", "וְאָמַר.", "אֵין", "אַתְּ", "יוֹדֵעַ", "מִשֵּׁם", "מַה", "אַתְּ", "מְחַיְיבוֹ.", "אִי", "מִשּׁוּם", "אִשְׁתּוֹ", "שֶׁלְּחוֹלֵץ", "אִי", "מִשּׁוּם", "אִשְׁתּוֹ", "שֶׁל", "מֵת.", "אָמַר", "רִבִּי", "יוֹסֵי", "מַה", "אַתְּ", "סָבוּר", "חֲלִיצָה", "קִנְיָין.", "אֵינָהּ", "אֶלָּא", "פְטוֹר.", "אֵין", "הָאַחִין", "חַיָיבִין", "עָלֶיהָ", "מִשֵּׁם", "אִשְׁתּוֹ", "שֶׁלַּחוֹלֵץ", "אֲבָל", "חַיָיבִין", "עָלֶיהָ", "מִשּׁוּם", "אִשְׁתּוֹ", "שְׁלַּמֵת."]

def opening (coWife : Bool) := coWife
def reply (throughDeceased : Bool) := throughDeceased

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem textualCase (first second : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 5).take 12 = ["בֵּין", "הוּא", "בֵין", "אַחִין", "אֵין", "חַיָיבִין", "עַל", "הַחֲלוּצָה", "אֲבָל", "חַיָיבִין", "עַל", "הַצָּרָה."]) ∧
    (opening first ≠ opening second ↔ first ≠ second) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

theorem consequence (deceased : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 69).take 3 = ["אֵינָהּ", "אֶלָּא", "פְטוֹר."] ∧
     (words.drop 72).take 13 = ["אֵין", "הָאַחִין", "חַיָיבִין", "עָלֶיהָ", "מִשֵּׁם", "אִשְׁתּוֹ", "שֶׁלַּחוֹלֵץ", "אֲבָל", "חַיָיבִין", "עָלֶיהָ", "מִשּׁוּם", "אִשְׁתּוֹ", "שְׁלַּמֵת."]) ∧
    (reply deceased ≠ opening false ↔ deceased = true) := by
  refine ⟨by decide, ?_⟩
  cases deceased <;> decide

end Talmud.YudanReleaseAndGrounds
