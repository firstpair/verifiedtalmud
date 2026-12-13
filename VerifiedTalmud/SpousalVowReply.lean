import VerifiedTalmud.Catalog
/-! 2:1:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SpousalVowReply
open Catalog

def words : List String := ["הָאוֹמֵר", "לְאִשְׁתּוֹ", "הֲרֵי", "אַתְּ", "עָלַי", "כְּאִימָּא.", "בִּיאָתֵךְ", "עָלַי", "כְּבִיאַת", "אִימָּא.", "כִּבְשַׂר", "אִימָּא.", "לֹא", "אָמַר", "כְּלוּם.", "אָמַר", "הַכִּכָּר", "הַזֶּה", "עָלַי", "כְּבִיאַת", "אִימָּא.", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הָאוֹמֵר", "לְאִשְׁתּוֹ.", "קוֹנָם", "אֵינִי", "מְשַׁמְּשֵׁיךְ.", "רַב", "אָמַר.", "אָסוּר.", "וּשְׁמוּאֵל", "אָמַר.", "מוּתָּר.", "מַה", "מְקַיֵים", "שְׁמוּאֵל", "בְּלֹא", "יַחֵל", "דְּבָרוֹ.", "כְּאִילּוּ", "בַּל", "יַחֵל", "דְּבָרוֹ.", "רַב", "כְּדַעְתֵּיהּ.", "תַּנָּיֵי", "דְבֵית", "רַב", "פְּלִיג.", "מְנַיִין", "לִנְדָרִים", "שֶׁהֵן", "מוּתָּרִין", "לָךְ", "מִן", "הַשָּׁמַיִם", "וּבְנֵי", "אָדָם", "נוֹהֲגִין", "בָּהֶן", "בְּאִיסּוּר", "כְּדֵי", "שֶׁלֹּא", "תְהֵא", "נוֹדֵר", "וּמְבַטֵּל.", "תַּלְמוּד", "לוֹמַר", "לֹא", "יַחֵל", "דְּבָרוֹ.", "שֶׁלֹּא", "יַעֲשֶׂה", "דְבָרָיו", "חוּלִין."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["רַב", "אָמַר."] else
  if p = «shmuel-(amora)» then atWords ["וּשְׁמוּאֵל"] else
  []

theorem premise :
    witness «rav» = [30] ∧
    witness «shmuel-(amora)» = [33] ∧
    atWords ["רַב", "אָמַר.", "אָסוּר."] = [30] ∧
    atWords ["וּשְׁמוּאֵל", "אָמַר.", "מוּתָּר."] = [33] := by decide

theorem analysis :
    witness «rav» = [30] ∧
    witness «shmuel-(amora)» = [33] ∧
    atWords ["מַה", "מְקַיֵים", "שְׁמוּאֵל"] = [36] ∧
    atWords ["רַב", "כְּדַעְתֵּיהּ."] = [46] := by decide

end Talmud.SpousalVowReply
