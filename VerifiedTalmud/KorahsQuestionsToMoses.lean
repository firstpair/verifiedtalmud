import VerifiedTalmud.Catalog
/-! 10:1:16–17. The two flags place the spot after Migdol and before the sea. A spot the size of a bean is impure; once it has spread over the whole it is pure. -/
namespace Talmud.KorahsQuestionsToMoses
open Catalog

def paragraph16 : List String := ["רַב", "אָמַר.", "קֹרַח", "עָשִׁיר", "גָּדוֹל", "הָיָה.", "תֵּיסַבְרִין", "שֶׁלְּפַרְעֹה", "נִגְלָה", "לוֹ", "בֵּין", "מִגְדּוֹל", "וּבֵין", "הַיָּם."]
def paragraph17 : List String := ["רַב", "אָמַר.", "קֹרַח", "אֶפִּיקֹרֻסִי", "הָיָה.", "מֶה", "עָשָׂה.", "עָמַד", "וְעָשָׂה", "טַלִּיּוֹת", "שֶׁכּוּלָּן", "תְּכֵלֶת.", "אֲתַא", "גַבֵּי", "מֹשֶׁה.", "אֲמַר", "לֵיהּ.", "מֹשֶׁה", "רַבֵּינוּ.", "טַלִּית", "שֶׁכּוּלָּהּ", "תְּכֵלֶת", "מָהוּ", "שֶׁתְּהֵא", "חַיֶיבֶת", "בַּצִּיצִית.", "אָמַר", "לוֹ.", "חַיֶיבֶת.", "דִּכְתִיב", "גְּדִילִים", "תַּעֲשֶׂה", "לָּךְ", "וגו׳.", "בַּיִת", "שֶׁהוּא", "מָלֵא", "סְפָרִים", "מָהוּ", "שֶׁיְּהֵא", "חַיָיב", "בִּמְזוּזָּה.", "אָמַר", "לוֹ.", "חַיָיב", "בִּמְזוּזָּה.", "דִּכְתִיב", "וּכְתַבְתָּם", "עַל", "מְזוּזוֹת", "בֵּיתֶךָ", "וגו׳.", "אָמַר", "לוֹ.", "בַּהֶרֶת", "כִּגְרִיס", "מָהוּ.", "אָמַר", "לוֹ.", "טָמֵא.", "פָּרְחָה", "בְכוּלּוֹ.", "אָמַר", "לוֹ.", "טָהוֹר.", "בְּאוֹתָהּ", "שָׁעָה", "אָמַר", "קֹרַח.", "אֵין", "תּוֹרָה", "מִן", "הַשָּׁמַיִם", "וְלֹא", "מֹשֶׁה", "נָבִיא", "וְלֹא", "אַהֲרֹן", "כֹּהֵן", "גָּדוֹל.", "בְּאוֹתָהּ", "הַשָּׁעָה", "אָמַר", "מֹשֶׁה.", "רִבּוֹן", "כָּל", "הָעוֹלָמִים.", "אִם", "נִבְרָא", "לָאָרֶץ", "פֶּה", "מִשֵּׁשֶׁת", "יְמֵי", "בְרֵאשִׁית", "הֲרֵי", "מוּטָּב.", "וְאִם", "לָאו", "יִבָּרֵא", "לָהּ", "מֵעַכְשָׁיו.", "וְאִם", "בְּרִיאָה", "יִבְרָא", "יְי."]

def words : List String := paragraph16 ++ paragraph17
abbrev between (pastMigdol beforeSea : Bool) := pastMigdol && beforeSea
abbrev impureSpot (brightSpot spreadOverAll : Bool) := brightSpot && !spreadOverAll

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «korach» then decide ((words.drop 2).take 1 = ["קֹרַח"]) else
  if p = «pharaoh» then decide ((words.drop 7).take 1 = ["שֶׁלְּפַרְעֹה"]) else
  if p = «moses» then decide ((words.drop 31).take 2 = ["מֹשֶׁה", "רַבֵּינוּ."]) else
  if p = «aaron» then decide ((words.drop 91).take 1 = ["אַהֲרֹן"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «korach» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 10).take 4 = ["בֵּין", "מִגְדּוֹל", "וּבֵין", "הַיָּם."]) ∧
    (between m s = true ↔ (m = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «korach» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 68).take 11 = ["בַּהֶרֶת", "כִּגְרִיס", "מָהוּ.", "אָמַר", "לוֹ.", "טָמֵא.", "פָּרְחָה", "בְכוּלּוֹ.", "אָמַר", "לוֹ.", "טָהוֹר."]) ∧
    (impureSpot true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KorahsQuestionsToMoses
