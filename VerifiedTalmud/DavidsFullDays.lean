import VerifiedTalmud.Catalog
/-! 2:5:7. The reply about Solomon’s future Temple allows no shortening of David’s appointed days. Within the allotted term, only its endpoint meets the condition. The preference for David’s justice over the future offerings is expressed as a refusal to shorten his days. Any positive advance within the term would violate that promise. -/
namespace Talmud.DavidsFullDays
open Catalog

def words : List String := ["אֵין", "דּוֹר", "שֶׁאֵין", "בּוֹ", "לֵיצָנִין.", "בְּדוֹרוֹ", "שֶׁל", "דָּוִד", "מֶה", "הָיוּ", "פְרוּצֵי", "הַדּוֹר", "עוֹשִׂין.", "הָיוּ", "הוֹלְכִים", "אֶצֶל", "חֲלוֹנוֹתָיו", "שֶׁל", "דָּוִד.", "אוֹמְרִין", "לוֹ.", "דָּוִד", "דָּוִד.", "אֵימָתַי", "יִבָּנֶה", "בֵית", "הַמִּקְדָּשׁ.", "אֵימָתַי", "בֵּית", "יי", "נֵלֵךְ.", "וְהָיְה", "דָּוִד", "אֹמֵר.", "אַף", "עַל", "פִּי", "שֶׁמִתְכַּוְונִין", "לְהַכְעִיסֵנִי", "יָבֹאוּ", "עָלַי", "אִם", "לֹא", "הָיִיתִי", "שָׂמֵחַ", "בְדִבְרֵיהֶם.", "דִּכְתִיב", "שָׂמַחְתִּי", "בְּאוֹמְרִים", "לִי", "בֵּית", "יְהֹוָה", "נֵלֵךְ.", "וְהָיָה", "כִּי", "יִמְלְאוּ", "יָמֶיךָ", "וְשָׁכַבְתָּ", "עִם", "אֲבוֹתֶיךָ.", "אָמַר", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְדָוִד.", "יָמִים", "שְׁלֵמִים", "אֲנִי", "מוֹנֶה", "לְךָ", "וְלֹא", "יָמִים", "חֲסֵרִים.", "כְּלוּם", "שְׁלֹמֹה", "בִנְךָ", "יִבְנֶה", "בֵית", "הַמִּקְדָּשׁ", "אֶלָּא", "לְהַקְרִיב", "קָרְבְּנוֹת", "צִבּוּר.", "חָבִיב", "עָלַי", "צְדָקָה", "וּמִשְׁפָּט", "שֶׁאַתָּה", "עוֹשֶׂה", "יוֹתֵר", "מִן", "הַקָּרְבַּן.", "שֶׁנֶּאֱמַר", "עֲשֶֹׂה", "צְדָקָה", "וּמִשְׁפָּט", "נִבְחָר", "לַה׳", "מִזָּבַח.]"]

def fullTerm (appointed earlier : Nat) := appointed - earlier = 0 ∧ earlier ≤ appointed

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 7).take 1 = ["דָּוִד"]) else
  if p = «king-solomon» then decide ((words.drop 75).take 1 = ["שְׁלֹמֹה"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 66).take 8 = ["יָמִים", "שְׁלֵמִים", "אֲנִי", "מוֹנֶה", "לְךָ", "וְלֹא", "יָמִים", "חֲסֵרִים."] ∧
     (words.drop 74).take 6 = ["כְּלוּם", "שְׁלֹמֹה", "בִנְךָ", "יִבְנֶה", "בֵית", "הַמִּקְדָּשׁ"]) ∧
    (fullTerm n t ↔ t = n) := by
  refine ⟨by decide, ?_⟩
  unfold fullTerm
  omega

theorem consequence (n a : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 84).take 9 = ["חָבִיב", "עָלַי", "צְדָקָה", "וּמִשְׁפָּט", "שֶׁאַתָּה", "עוֹשֶׂה", "יוֹתֵר", "מִן", "הַקָּרְבַּן."]) ∧
    (0 < a → a ≤ n → ¬fullTerm n (n-a)) := by
  refine ⟨by decide, ?_⟩
  unfold fullTerm
  omega

end Talmud.DavidsFullDays
