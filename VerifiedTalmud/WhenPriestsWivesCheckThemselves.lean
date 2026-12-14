import VerifiedTalmud.Catalog
/-! 1:6:1–2. The first flag selects Rebbi Jehudah’s view, the second the time she finishes eating heave. He requires a check both when she starts and when she stops. Rebbi Jehudah is the Tanna Rabbi Yehuda bar Il’ai. The first flag marks a menstruating woman, the second that her period was interrupted by a time of purity. The Halakhah explains the exemption as one whose period was not interrupted. -/
namespace Talmud.WhenPriestsWivesCheckThemselves
open Catalog

def paragraph1 : List String := ["משנה:", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ", "דַּיָיהּ", "שָׁעָתָהּ", "צְרִיכָה", "לִהְיוֹת", "בּוֹדֶקֶת", "חוּץ", "מִן", "הַנִּידָּה", "וְהַיּוֹשֶׁבֶת", "לְדַם", "טוֹהַר.", "וְהַמְשַׁמֶּשֶׁת", "בָּעִדִים", "חוּץ", "מִן", "הַיּוֹשֶׁבֶת", "עַל", "דַּם", "טוֹהַר", "וּבְתוּלָה", "שֶׁדָּמֶיהָ", "טְהוֹרִין.", "וּפַעֲמַיִם", "שֶׁהִיא", "צְרִיכָה", "לִהְיוֹת", "בּוֹדֶקֶת", "בְּשַׁחֲרִית", "וּבֵין", "הַשְּׁמָשׁוֹת", "וּבְשָׁעָה", "שֶׁהִיא", "עוֹבֶרֶת", "לְשַׁמֵּשׁ", "אֶת", "בֵּיתָהּ.", "יְתֵירוֹת", "עֲלֵיהֶן", "הַכֹּהֲנוֹת", "בְּשָׁעָה", "שֶׁהֵן", "אוֹכְלוֹת", "בַּתְּרוּמָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "בְּשָׁעַת", "עֲבָרָתָן", "מִלֶּאֱכוֹל", "תְּרוּמָה."]
def paragraph2 : List String := ["הלכה:", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ", "דַּיָיהּ", "שָׁעָתָהּ", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "חוּץ", "מִן", "הַנִּידָּה", "שֶׁלֹּא", "הִפְסִיקָה", "לָהּ", "טַהֳרָה.", "וְהַמְשַׁמֶּשֶׁת", "בָּעִדִים.", "כֵּינִי", "מַתְנִיתָא.", "צְרִיכָה", "שֶׁתְּשַׁמֵּשׁ", "בָּעִדִּים.", "וּבְתוּלָה", "שֶדָּמֶיהָ", "טְהוֹרִין.", "כֵּינִי", "מַתְנִיתָא.", "תִּינּוֹקֶת", "שֶׁלֹּא", "הִגִּיעַ", "זְמַנָּהּ", "לִרְאוֹת", "וְנִישֵּׂאת."]

def words : List String := paragraph1 ++ paragraph2
abbrev checksAtHeave (yehudaView finishing : Bool) := !finishing || yehudaView
abbrev exemptFromChecking (menstruating interrupted : Bool) := menstruating && !interrupted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 5 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "בְּשָׁעַת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 6 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "בְּשָׁעַת", "עֲבָרָתָן"]) ∧
    (checksAtHeave true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 66).take 7 = ["חוּץ", "מִן", "הַנִּידָּה", "שֶׁלֹּא", "הִפְסִיקָה", "לָהּ", "טַהֳרָה."]) ∧
    (exemptFromChecking true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhenPriestsWivesCheckThemselves
