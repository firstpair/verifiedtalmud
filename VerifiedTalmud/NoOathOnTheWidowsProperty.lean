import VerifiedTalmud.Catalog
/-! 9:5:1–2. The first flag marks an oath on her heirs; it is allowed unless he also wrote that he waives it against them. Once the husband renounced vow and oath, his heirs may not impose one; the third flag marks the two rabbis’ statement that this holds even for property she took over after his death, the second flag. -/
namespace Talmud.NoOathOnTheWidowsProperty
open Catalog

def paragraph1 : List String := ["משנה:", "כָּתַב", "לָהּ", "נֶדֶר", "וּשְׁבוּעָה", "אֵין", "לִי", "עָלַיִיךְ", "אֵינוֹ", "יָכוֹל", "לְהַשְׁבִּיעָהּ", "אֲבָל", "מַשְׁבִּיעַ", "הוּא", "אֶת", "הַיּוֹרְשִׁין", "וְאֵת", "הַבָּאִין", "בִּרְשׁוּתָהּ.", "שְׁבוּעָה", "אֵין", "לִי", "עָלַיִיךְ", "וְעַל", "יוֹרְשַׁיִיךְ", "וְעַל", "הַבָּאִין", "בִּרְשׁוּתֵיךְ", "הוּא", "אֵינוֹ", "יָכוֹל", "לְהַשְׁבִּיעָהּ", "לֹא", "אוֹתָהּ", "וְלֹא", "אֶת", "יוֹרְשֶׁיהָ", "וְלֹא", "אֶת", "הַבָּאִין", "בִּרְשׁוּתָהּ", "אֲבָל", "יוֹרְשִׁין", "מַשְׁבִּיעִין", "אוֹתָהּ", "וְאֶת", "יוֹרְשֶׁיהָ", "וְאֵת", "הַבָּאִין", "בִּרְשׁוּתָהּ."]
def paragraph2 : List String := ["הלכה:", "כָּתַב", "לָהּ.", "נֶדֶר", "וּשְׁבוּעָה", "אֵין", "לִי", "עָלַיִיךְ", "כול׳.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן", "אָמְרִין.", "לֹא", "סוֹף", "דָּבָר", "בִּנְכָסִים", "שֶׁנִּשְׁתַּלְּטָה", "בָהֶן", "בְּחַיֵּי", "בַעֲלָהּ.", "אֶלָּא", "אֲפִילוּ", "בִּנְכָסִין", "שֶׁנִּשְׁתַּלְּטָה", "בָהֶן", "לְאַחַר", "מִיתַת", "הַבַּעַל", "אֵין", "הַיּוֹרְשִׁין", "מַשְׁבִּיעִין", "אוֹתָהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev husbandMayImpose (onHerHeirs wroteHeirsToo : Bool) := onHerHeirs && !wroteHeirsToo
abbrev heirsBarred (renounced managedAfterDeath extendedRule : Bool) := renounced && (!managedAfterDeath || extendedRule)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 59).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 11).take 8 = ["אֲבָל", "מַשְׁבִּיעַ", "הוּא", "אֶת", "הַיּוֹרְשִׁין", "וְאֵת", "הַבָּאִין", "בִּרְשׁוּתָהּ."]) ∧
    (husbandMayImpose true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 73).take 12 = ["אֶלָּא", "אֲפִילוּ", "בִּנְכָסִין", "שֶׁנִּשְׁתַּלְּטָה", "בָהֶן", "לְאַחַר", "מִיתַת", "הַבַּעַל", "אֵין", "הַיּוֹרְשִׁין", "מַשְׁבִּיעִין", "אוֹתָהּ."]) ∧
    (heirsBarred true a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoOathOnTheWidowsProperty
