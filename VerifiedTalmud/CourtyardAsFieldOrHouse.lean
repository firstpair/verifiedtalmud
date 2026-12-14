import VerifiedTalmud.Catalog
/-! 5:4:2–3. Let h be the half payment of an innocuous ox and d the full damage. The third flag carries the Sages’ view that a courtyard is like a house, where the owner says “bring it in and I will guard it.” Rabbi treats it as a field. -/
namespace Talmud.CourtyardAsFieldOrHouse
open Catalog

def paragraph2 : List String := ["הלכה:", "הִכְנִיס", "שׁוֹר", "לַחֲצַר", "בַּעַל", "הַבַּיִת", "כול׳.", "הִכְנִיס", "שׁוֹר", "לַחֲצַר", "בַּעַל", "הַבַּיִת", "שֶׁלֹּא", "בִּרְשׁוּת", "וּבָא", "שׁוֹר", "מִמָּקוֹם", "אַחֵר.", "נַגַח", "נָגַף", "נָשַׁךְ", "רָבַץ", "בָּעַט", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים.", "עַל", "הַשֵּׁן", "וְעַל", "הָרֶגֶל", "חַיָיב.", "עַל", "הַנְּגִיחָה", "וְעַל", "הַנְּגִיפָה", "וְעַל", "הַנְּשִׁיכָה", "וְעַל", "הָרְבִיצָה", "וְעַל", "הַבְּעִיטָה", "וְעַל", "הַדְּחִיָיה", "תָּם", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק.", "מוּעָד", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "מִן", "הָעֲלִיָיה."]
def paragraph3 : List String := ["רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "הֲלָכָה", "כְרִבִּי.", "רַב", "זְעִירָא", "אָמַר.", "הֲלָכָה", "כְרִבִּי.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "הַכֹּל", "מוֹדִין", "בַּבַּיִת", "שֶׁהוּא", "אוֹמֵר", "לוֹ.", "הִכָּנֵס", "וַאֲנִי", "מְשַׁמְּרוֹ.", "הַכֹּל", "מוֹדִין", "בַּשָּׂדֶה", "שֶׁאוֹמֵר", "לוֹ.", "הַכְנִיסֵהוּ", "וְשׁוֹמְרֵהוּ.", "מַה", "פְלִיגִין.", "בֶּחָצֵר.", "רִבִּי", "אוֹמֵר.", "חָצֵר", "כְּשָׂדֶה.", "וַחֲכָמִים", "אוֹמְרִים.", "חָצֵר", "כַּבַּיִת.", "תַּמָּן", "תַּנִּינָן.", "הַמַּגְדִּישׁ", "בְּתוֹךְ", "שְׂדֵה", "חֲבֵירוֹ", "שֶׁלֹּא", "בִּרְשׁוֹת.", "גְּדִישִׁים", "בַּשָּׂדֶה", "כְכֵלִים", "בַּבַּיִת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן.", "תִּיפְתָּר", "בָּהִיא", "דְאִית", "לָהּ", "מִסְגָּר."]

def words : List String := paragraph2 ++ paragraph3
abbrev ownerGuards (house courtyard courtLikeHouse : Bool) := house || (courtyard && courtLikeHouse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 58).take 3 = ["רַב", "יְהוּדָה", "בְשֵׁם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 60).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rav-zera» then decide ((words.drop 64).take 3 = ["רַב", "זְעִירָא", "אָמַר."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 69).take 3 = ["אָמַר", "רִבִּי", "יִרְמְיָה."]) else
  if p = «rabi» then decide ((words.drop 91).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  false

theorem textualCase (d h : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 48).take 4 = ["תָּם", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]) ∧
    (d = 2 * h → h + h = d ∧ h ≤ d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 97).take 2 = ["חָצֵר", "כַּבַּיִת."]) ∧
    (ownerGuards false true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.CourtyardAsFieldOrHouse
