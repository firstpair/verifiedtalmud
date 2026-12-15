import VerifiedTalmud.Catalog
/-! 3:5:24–25. The flags mark a mourner and an overturned bed. Rebbi Crispus in the name of Rebbi Joḥanan derives the custom from “they sat with him towards the ground”; Rebbi Jonah and Rebbi Yose in the name of Rebbi Simeon ben Laqish say that he wakes at night and remembers that he is a mourner. Rebbi Yose here is the Amora, identified by the project’s convention with Rabbi Yose bar Zevida. The flags mark refusing to overturn the bed and saying “I am overturning it”. Because he refuses to overturn the bed one does not listen to him; if he overturns it, one listens to him. -/
namespace Talmud.OverturnedBedsOfTheMourner
open Catalog

def paragraph24 : List String := ["וּמְנָיִין", "לִכְפִיַית", "הַמִּיטּוֹת.", "רִבִּי", "קְרִיסְפִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ.", "עַל", "הָאָרֶץ", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ.", "אֶלָּא", "דָבָר", "שֶׁהוּא", "סָמוּךְ", "לָאָרֶץ.", "מִיכָּן", "שֶׁהָיוּ", "יְשֵׁינִין", "עַל", "מִיטּוֹת", "כְּפוּיוֹת.", "בַּר", "קַפָּרָא", "אָמַר.", "אֵיקוֹנִין", "אַחַת", "טוֹבָה", "הָיְתָה", "לִי", "בְתוֹךְ", "בֵּיתְךָ", "וּגְרַמְתָּנִי", "לִכְפּוֹתָהּ.", "אַף", "אַתְּ", "כְּפֵה", "מִיטָּתָךְ.", "וְאִית", "דְּמַפְקִין", "לִישְׁנָא.", "יִכְפֶּה", "הַסִּרְסוּר.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "חַד", "אָמַר.", "מִפְּנִי", "מַה", "הוּא", "יָשֵׁן", "עַל", "מִיטָּה", "כְפוּיָה.", "כְּדֵי", "שֶׁיְּהֵא", "נֵיעוּר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא", "אָבֵל.", "וְחוֹרָנָה", "אָמַר.", "מִתּוֹךְ", "שֶׁהוּא", "יָשֵׁן", "עַל", "גַּבֵּי", "מִיטָּה", "כְפוּיָה", "הוּא", "נֵיעוּר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא", "אָבֵל."]
def paragraph25 : List String := ["אָמַר.", "אֵינִי", "כוֹפֶה", "אֶת", "הַמִּיטָּה.", "הֲרֵי", "אֲנִי", "יָשֵׁן", "עַל", "גַּבֵּי", "הַסַּפְסָל.", "אֵין", "שׁוֹמְעִין", "לוֹ.", "מִפְּנֵי", "שֶׁאָמַר.", "אֵינִי", "כוֹפֶה", "אֶת", "הַמִּיטָּה.", "אֲבָל", "אִם", "אָמַר.", "הֲרֵי", "אֲנִי", "כוֹפֶה", "אֶת", "הַמִּיטָּה.", "שׁוֹמְעִין", "לוֹ.", "מַתְנִיתָא", "לֹא", "אָמְרָה", "כֵן", "אֶלָּא", "וּכְשֶׁמַּבְרִין", "אוֹתוֹ", "כָּל", "הָעָם", "מְסוּבִּין", "עַל", "הָאָרֶץ", "וְהוּא", "מֵיסֵב", "עַל", "הַסַּפְסָל.", "בְּכֹהֵן", "גָּדוֹל.", "הָא", "בְכֹהֵן", "הֶדֵיוֹט", "לֹא.", "וּבְרַבִּים.", "הָא", "בְיָחִיד", "לֹא.", "וְלָא", "עָבְדִין", "כֵּן."]

def words : List String := paragraph24 ++ paragraph25
abbrev wakesAware (mourner overturned : Bool) : Bool := mourner && overturned
abbrev heeded (refusesToOverturn overturns : Bool) : Bool := !refusesToOverturn && overturns

def inPassage (p : Person) : Bool :=
  if p = «rebbi-crispus» then decide ((words.drop 3).take 2 = ["רִבִּי", "קְרִיסְפִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «bar-kappara» then decide ((words.drop 31).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 52).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 54).take 2 = ["וְרִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 58).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 71).take 6 = ["כְּדֵי", "שֶׁיְּהֵא", "נֵיעוּר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא"]) ∧
    (wakesAware true o = o ∧ wakesAware false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 98).take 8 = ["הֲרֵי", "אֲנִי", "יָשֵׁן", "עַל", "גַּבֵּי", "הַסַּפְסָל.", "אֵין", "שׁוֹמְעִין"]) ∧
    (heeded true b = false ∧ heeded false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OverturnedBedsOfTheMourner
