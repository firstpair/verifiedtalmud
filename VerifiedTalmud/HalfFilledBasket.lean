import VerifiedTalmud.Catalog
/-! 1:4:2–3. The first flag marks a small bundle tied for the market, and the second a large bundle that he will retie as small ones for the market. Amounts are counted in half baskets, so 1 is half a basket, 2 a whole one and 4 two baskets. Liability begins when the intended amount is reached. -/
namespace Talmud.HalfFilledBasket
open Catalog

def paragraph2 : List String := ["הלכה:", "מָאן", "דִּי", "יָרִים", "פֶּקְסוֹסֵיהּ", "מָאן", "דִּי", "יָרִים", "שֶׁלְקוֹקֵיהּ.", "הָיָה", "מְפַקֵּס", "רִאשׁוֹן", "רִאשׁוֹן", "וּמְשַׁלֵּק", "רִאשׁוֹן", "רִאשׁוֹן", "לֹא", "נִטְבְּלוּ", "עַד", "שֶׁיְפַקֵּס", "כׇּל", "צוֹרְכּוֹ", "וְיִשְלוֹק", "כׇּל", "צוֹרְכּוֹ.", "פִּיקֵּס", "וְשִׁילֵּק", "בִּרְשׁוּת", "הַהֶקְדֵּשׁ", "וּפְדָיוֹ", "אָגְדוֹ", "צִּינוֹק", "גָּדוֹל", "לַשָּׂדֶה.", "אֲבָל", "אִם", "אָגְדוֹ", "צִּינוֹק", "קָטוֹן", "לַשּׁוּק", "נִטְבָּל.", "רִבִּי", "עֶזְרָא", "בָּעֵי", "אֲדַיִין", "לֹא", "נִגְמְרָה", "מְלֶאכֶת", "הַשָּׂדֶה", "וְאַתְּ", "אָמַר", "הָכֵין.", "אֶלָּא", "כֵינִי", "אָגְדוֹ", "צִּינוֹק", "גָּדוֹל", "בַּשָּׂדֶה", "וְהוּא", "עָתִיד", "לְאוֹגְדוֹ", "צִּינוֹק", "קָטָן", "לַשּׁוּק", "נִטְבָּל."]
def paragraph3 : List String := ["הָיְתָה", "כַלְכָּלָה", "אַחַת", "וּבְדַעְתּוֹ", "לְמַלְאוֹת", "אֶת", "חֶצְיָיהּ", "כֵּיוָן", "שֶׁמִּילֵּא", "חֶצְיָיהּ", "נִטְבְּלָה.", "בְּדַעְתּוֹ", "לְמַלְאוֹת", "אֶת", "כּוּלָּהּ", "לֹא", "נִטְבְּלָה", "עַד", "שֶׁיְּמַלֵּא", "אֶת", "כּוּלָּהּ.", "הָיוּ", "שְׁתַּיִם", "וּבְדַעְתּוֹ", "לְמַלְאוֹת", "שְׁתֵּיהֶן", "לֹא", "נִטְבְּלוּ", "עַד", "שֶׁיְמַלֵּא", "שְׁתֵיהֶן.", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בְּמוֹלִיךְ", "לַשּׁוּק.", "אֲבָל", "בְּמוֹלִיךְ", "לְבֵיתוֹ", "אוֹכֵל", "מֵהֶן", "עֲרַאי", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְבֵיתוֹ.", "מַה", "בֵּין", "הַמּוֹלִיךְ", "לַשּׁוּק.", "מַה", "בֵּין", "הַמּוֹלִיךְ", "לְבֵיתוֹ.", "בְּשָׁעָה", "שֶׁהוּא", "מוֹלִיךְ", "לְבֵיתוֹ", "בְּדַעְתּוֹ", "הַדָּבָר", "תֵָּלוּי.", "וּבְשָׁעָה", "שֶׁהוּא", "מוֹלִיךְ", "לַשּׁוּק", "לא", "בְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי", "בְּדַעַת", "הַלְּקוּחוֹת", "הַדָּבָר", "תָּלוּי", "שֶׁמָּא", "יִמְצָא", "לְקוּחוֹת", "וְנִטְבְּלוּ", "מִיַּד."]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (bundledSmallForMarket willRebundle : Bool) := bundledSmallForMarket || willRebundle
abbrev tithable (intended filled : Nat) : Bool := intended ≤ filled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ezra» then decide ((words.drop 41).take 2 = ["רִבִּי", "עֶזְרָא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-ezra» = true ∧
     (words.drop 58).take 6 = ["וְהוּא", "עָתִיד", "לְאוֹגְדוֹ", "צִּינוֹק", "קָטָן", "לַשּׁוּק"]) ∧
    (liable false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-ezra» = true ∧
     (words.drop 76).take 9 = ["בְּדַעְתּוֹ", "לְמַלְאוֹת", "אֶת", "כּוּלָּהּ", "לֹא", "נִטְבְּלָה", "עַד", "שֶׁיְּמַלֵּא", "אֶת"]) ∧
    (tithable 1 1 = true ∧ tithable 2 1 = false ∧ tithable 2 2 = true ∧ tithable 4 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfFilledBasket
