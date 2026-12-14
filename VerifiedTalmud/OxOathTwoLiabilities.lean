import VerifiedTalmud.Catalog
/-! 3:9:19. A true flag marks the oath of deposit and a false one the oath of utterance. Number the four listed outcomes from zero. -/
namespace Talmud.OxOathTwoLiabilities
open Catalog

def words : List String := ["קָרוֹב", "מָהוּ", "לְחַיֵיב", "עָלָיו", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "יָיבֹא", "כְהָדָא", "דָּמַר", "רִבִּי", "בָּא", "(בַּר)", "שְׁמוּאֵל.", "שְׁבוּעָה", "שֶׁנָּתַן", "פְּלוֹנִי", "לִפְלוֹנִי", "מְנָה.", "נִמְצָא", "שֶׁלֹּא", "נָתַן.", "מֵאַחַר", "שֶׁאֵין", "בְּיָדוֹ", "לָבֹא", "וְאֵין", "בְּיָדוֹ", "לְשֶׁעָבַר.", "אוֹ", "כְהָדָא.", "אָמַר", "לוֹ.", "הֵיכָן", "שׁוֹרִי.", "אָמַר", "לוֹ.", "אֵינִי", "יוֹדֵעַ", "מָה", "אַתָּה", "סָח.", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "אָבַד.", "מַשְׁבִּיעֲךָ", "אֲנִי.", "וְאָמַר", "אָמֵן.", "פָּטוּר.", "רַב", "אָמַר.", "פָּטוּר", "מִשְּׁבוּעַת", "פִּיקָּדוֹן", "וְחַיָיב", "מִשְּׁבוּעַת", "בִּיטּוּי.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מֵאַחַר", "שֶׁמִּצְוָה", "לְהַפִּיסוֹ", "אֵין", "חַיָיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "עַל", "דַּעְתֵּיהּ", "דְּרַב", "אֵינוֹ", "מְצֻוֶּה", "לְהַפִּיסוֹ.", "מְפַיְיסוֹ", "עַל", "הָאֱמֶת", "וְאֵינוֹ", "מְפַיְיסוֹ", "עַל", "הַשֶׁקֶר."]

abbrev ravLiable (deposit : Bool) := !deposit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 55).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 63).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 6 = ["פָּטוּר", "מִשְּׁבוּעַת", "פִּיקָּדוֹן", "וְחַיָיב", "מִשְּׁבוּעַת", "בִּיטּוּי."]) ∧
    (ravLiable d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 8 = ["וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "אָבַד."]) ∧
    (k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OxOathTwoLiabilities
