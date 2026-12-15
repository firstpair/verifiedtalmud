import VerifiedTalmud.Catalog
/-! 2:5:1–2. The flags mark that it lay on the storekeeper’s chair or counter and that it lay between the counter and the storekeeper. What lies between belongs to him; what is elsewhere in the store belongs to the finder. Rebbi Eleazar (the Jerusalem Talmud’s Rebbi Lazar, taken as Rabbi Elazar ben Pedat) reads it as what is on the storekeeper’s chair or counter, which is his. -/
namespace Talmud.FoundOnTheStorekeepersCounter
open Catalog

def paragraph1 : List String := ["משנה:", "מָצָא", "בַחֲנוּת", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "בֵּין", "הַתֵּיבָה", "וְלַחֶנְוָונִי", "הֲרֵי", "הוּא", "שֶׁל", "חֶנְוָווִי.", "לִפְנֵי", "הַשּׁוּלְחָנִי", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "בֵּין", "הַכִּיסֵּא", "וְלַשּׁוּלְחָנִי", "הֲרֵי", "הוּא", "שֶׁל", "שּׁוּלְחָנִי.", "הַלּוֹקֵחַ", "פֵּירוֹת", "מֵחֲבֵירוֹ", "אוֹ", "שֶׁשִּׁילַּח", "לוֹ", "חֲבֵירוֹ", "פֵירוֹת", "וּמָצָא", "בְתוֹכוֹ", "מָעוֹת", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "וְאִם", "הָיוּ", "צְרוּרִין", "נוֹטֵל", "וּמַכְרִיז.", "אַף", "הַשִּׂמְלָה", "הָיְתָה", "בִּכְלָל", "כָּל", "אֵילּוּ", "וְלָמָּה", "יָצָאת.", "לְהַקִּישׁ", "אֵלֶיהָ", "לוֹמַר", "לָךְ", "מַה", "שִׂמְלָה", "מְיוּחֶדֶת", "שֶׁיֵּשׁ", "בָּהּ", "סֵימָנִין", "וְיֵשׁ", "לָהּ", "תּוֹבְעִין", "אַף", "כָּל", "דָּבָר", "שֶׁיֵּשׁ", "בָּהּ", "סֵימָנִין", "וְיֵשׁ", "לָהּ", "תּוֹבְעִין", "חַיָיב", "לְהַכְרִיז."]
def paragraph2 : List String := ["הלכה:", "מָצָא", "בַחֲנוּת", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ", "כול׳.", "אָמַר", "רִבִּי", "לָעְזָר.", "כֵּינִי", "מַתְנִיתָא.", "עַל", "גַּבֵּי", "כִסֵּא", "שֶׁלּוֹ", "עַל", "גַּבֵּי", "תֵיבָה", "שֶׁלּוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev storekeepers (onHisSeatOrCounter betweenCounterAndOwner : Bool) : Bool := onHisSeatOrCounter || betweenCounterAndOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 85).take 1 = ["לָעְזָר."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 6 = ["בֵּין", "הַתֵּיבָה", "וְלַחֶנְוָונִי", "הֲרֵי", "הוּא", "שֶׁל"]) ∧
    (storekeepers c true = true ∧ storekeepers false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 88).take 7 = ["עַל", "גַּבֵּי", "כִסֵּא", "שֶׁלּוֹ", "עַל", "גַּבֵּי", "תֵיבָה"]) ∧
    (storekeepers true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FoundOnTheStorekeepersCounter
