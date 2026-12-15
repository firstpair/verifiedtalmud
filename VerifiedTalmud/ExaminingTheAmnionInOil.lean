import VerifiedTalmud.Catalog
/-! 3:3:4–5. The first flag marks examination in oil rather than water, the second in sunlight. Water dissolves it, so it is examined in oil, and only in sunlight. Abba Shaul says a person is formed from the navel. The baraita then compares two eyes, two nostrils, two hands, the navel and the body to fly drops: eight in all. Rebbi Jonathan, the Tanna, describes the arms as crimson threads. -/
namespace Talmud.ExaminingTheAmnionInOil
open Catalog

def paragraph4 : List String := ["אֵי", "זֶהוּ", "שְׁפִיר", "מְרוּקָם", "שֶׁאָמְרוּ.", "כָּל", "שֶׁתְּחִילַּת", "בִּרְיָיתוֹ", "דוֹמֶה", "לְרָשׁוֹן.", "אֵין", "בּוֹדְקִין", "אוֹתוֹ", "בַּמַּיִם", "מִפְּנֵי", "שֶׁהֵן", "עַזִּין", "וְעוֹכְרִין", "אוֹתוֹ.", "אֶלָּא", "בַשֶׁמֶן", "מִפְּנֵי", "שֶׁהוּא", "מָתוּן", "וּמְזַגְזֵג.", "וְאֵין", "בּוֹדְקִין", "אוֹתוֹ", "אֶלָּא", "בַחַמָּה."]
def paragraph5 : List String := ["תַּנֵּי.", "אַבָּא", "שָׁאוּל", "אוֹמֵר.", "מִטִּיבּוּרוֹ", "אָדָם", "נוֹצַר", "וּמְשַׁלֵּחַ", "שָׁרָשִׁין", "מִיכָּן", "וּמִיכָּן.", "תַּנֵּי.", "רוֹאִין", "שְׁתֵּי", "עֵינָיו", "כְּמִין", "שְׁתֵּי", "טִיפִּין", "שֶׁלַּזְּבוּב.", "שְׁנֵי", "נְקוֹבֵי", "חוֹטְמוֹ", "כְּמִין", "שְׁתֵּי", "טִיפִּין", "שֶׁל", "זְּבוּב.", "פִּיו", "פָתוּחַ", "כִּשְׂעוֹרָה.", "רוֹאִין", "שְׁתֵּי", "יָדָיו", "כְּמִין", "שְׁתֵּי", "טִיפִּין", "שֶׁלַּזְּבוּב.", "טִיבּוּרוֹ", "כְּמִין", "טִיפָּה", "שֶׁל", "זְבוּב.", "גְּוִיָיתוֹ", "כְּטִיפָּה", "שֶׁלַּזְּבוּב.", "וְאִם", "הָיְתָה", "נְקֵיבָה", "גְּוִיָיתָהּ", "מָתוּחַ", "כִּשְׂעָרָה.", "תַּנֵי.", "רִבִּי", "יוֹנָתָן", "אוֹמֵר.", "רוֹאִין", "שְׁתֵּי", "זְרוֹעוֹתָיו", "כְּמִין", "שְׁנֵי", "חוּטִּין", "שֶׁל", "זְהוֹרִית", "וּשְׁאָר", "כָּל", "אֵיבָרָיו", "כְּמִין", "גּוֹלֶם", "מְצוּמָּתִים.", "וּפִיתּוּחַ", "יָדַיִם", "וְרַגְלַיִם", "אֵין", "לֹו", "אֲדַיִין.", "וְעָלָיו", "הוּא", "מְפוֹרָשׁ", "בַּקַּבָלָה", "גּוֹלְמִי", "רָאוּ", "עֵינֶיךָ", "וְעַל", "סִפְרְךָ", "כּוּלָּם", "יִכָּתֵבוּ", "יָמִים", "יוּצָרוּ", "וְלֹא", "אֶחָד", "בָּהֶם."]

def words : List String := paragraph4 ++ paragraph5
abbrev checkMedium (oil sunlight : Bool) : Bool := oil && sunlight
abbrev flyDrops : List Nat := [2, 2, 2, 1, 1]

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 31).take 2 = ["אַבָּא", "שָׁאוּל"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 82).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 19).take 5 = ["אֶלָּא", "בַשֶׁמֶן", "מִפְּנֵי", "שֶׁהוּא", "מָתוּן"]) ∧
    (checkMedium o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 34).take 3 = ["מִטִּיבּוּרוֹ", "אָדָם", "נוֹצַר"]) ∧
    (flyDrops.sum = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminingTheAmnionInOil
