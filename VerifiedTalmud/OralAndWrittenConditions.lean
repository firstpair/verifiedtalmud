import VerifiedTalmud.Catalog
/-! 4:1:5. The two anonymous positions associated with Rabbi Yoḥanan and Rabbi Yudan bar Shimon speak of different promises. Their conditions agree for every combination of oral and written observance. Neglect of either form of teaching is enough to fail both tests, even when the other is kept. -/
namespace Talmud.OralAndWrittenConditions
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "נֶאֶמְרוּ", "דְבָרִים", "בְּפֶה", "וְנֶאֶמְרוּ", "דְבָרִים", "בִּכְתָב", "וְאֵין", "אָנוּ", "יוֹדְעִין", "(אֵילּוּ)", "[אֵיזֶה", "מֵהֶן]", "חָבִיבִים.", "אֶלָּא", "מִן", "מָה", "דִכְתִיב", "כִּי", "עַל", "פִּי", "הַדְּבָרִים", "הָאֵלֶּה", "כָּרַתִּי", "אִתְּךָ", "בְּרִית", "וְאֶת", "יִשְׂרָאֵל.", "הָדָא", "אָמְרָה.", "אוֹתָן", "שֶׁבַּפֶּה", "חָבִיבִין.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "יוּדָן", "בֵּירִבִּי", "שִׁמְעוֹן.", "חַד", "אָמַר.", "אִם", "שִׁימַּרְתָּ", "מַה", "שֶׁבַּפֶּה", "וְשִׁימַּרְתָּ", "מַה", "שְׁבִּכְתָב", "אֲנִי", "כוֹרֵת", "אִתְּךָ", "בְרִית.", "וְאִם", "לָאו", "אֵינִי", "כוֹרֵת", "אִתְּךָ", "בְרִית.", "וְחוֹרָנָה", "אָמַר.", "אִם", "שִׁימַּרְתָּ", "מַה", "שֶׁבַּפֶּה", "וְשִׁימַּרְתָּ", "מַה", "שְׁבִּכְתָב", "אַתְּ", "נוֹטֵל", "שָׂכָר.", "וְאִם", "לָאו", "אֵין", "אַתְּ", "נוֹטֵל", "שָׂכָר.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לִֵוי.", "עֲלֵיהֶם", "וַעֲלֵיהֶם", "דְּבָרִים", "הַדְּבָרִים", "כָּל", "בְּכָל.", "מִקְרָא", "וּמִשְׁנָה", "וְתַלְמוּד", "וָאֲגָדָה.", "וַאֲפִילוּ", "מַה", "שֶׁתַּלְמִיד", "וָותִיק", "עָתִיד", "לְהוֹרוֹת", "לִפְנֵי", "רַבּוֹ", "כְּבָר", "נֶאֱמַר", "לְמֹשֶׁה", "מִסִּינַי.", "הָדָא", "הוּא", "דִכְתִיב", "יֵשׁ", "דָּבָר", "שֶׁיֹּאמַר", "רְאֵה", "זֶה", "חָדָשׁ", "הוּא.", "וַחֲבֵירוֹ", "מֵשִׁיבוֹ.", "כְּבָר", "הָיָה", "לְעוֹלָמִים", "אֲשֶׁר", "הָיוּ", "מִלְּפָנֵינוּ."]

def covenant (oral written : Bool) := oral && written
def reward (oral written : Bool) := if oral then written else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (o w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 11 = ["אִם", "שִׁימַּרְתָּ", "מַה", "שֶׁבַּפֶּה", "וְשִׁימַּרְתָּ", "מַה", "שְׁבִּכְתָב", "אֲנִי", "כוֹרֵת", "אִתְּךָ", "בְרִית."] ∧
     (words.drop 66).take 10 = ["אִם", "שִׁימַּרְתָּ", "מַה", "שֶׁבַּפֶּה", "וְשִׁימַּרְתָּ", "מַה", "שְׁבִּכְתָב", "אַתְּ", "נוֹטֵל", "שָׂכָר."]) ∧
    (covenant o w = reward o w) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

theorem consequence (o w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 58).take 6 = ["וְאִם", "לָאו", "אֵינִי", "כוֹרֵת", "אִתְּךָ", "בְרִית."] ∧
     (words.drop 76).take 6 = ["וְאִם", "לָאו", "אֵין", "אַתְּ", "נוֹטֵל", "שָׂכָר."]) ∧
    ((covenant o w = false ∧ reward o w = false) ↔ o = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

end Talmud.OralAndWrittenConditions
