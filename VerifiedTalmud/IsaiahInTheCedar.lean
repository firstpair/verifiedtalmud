import VerifiedTalmud.Catalog
/-! 10:2:13. The first flag marks that the cedar swallowed him, the second that the fringe of his coat remained outside. Manasseh, son of Hezekiah, killed Isaiah, who was equal to Moses, to whom God spoke mouth to mouth. The verse about Amon is cited for new sins. -/
namespace Talmud.IsaiahInTheCedar
open Catalog

def words : List String := ["כַּד", "דְּקָם", "מְנַשֶּׁה", "הַוָה", "פרי", "חוֹרֵי", "יְשַׁעְיָה.", "בָּעֵי", "מִיקְטְלוּנֵיהּ", "וְהוּא", "עֲרַק", "מִן", "קֳדָמוֹיי.", "עֲרַק", "לְאַרְזָא", "וּבְלָעֵיהּ", "אַרְזָא.", "חֲסַר", "צִיצִתָא", "דְגוּלְתֵיהּ.", "אֲתוֹן", "וְאָמְרִין", "קֳדָמוֹי.", "אֲמַר", "לוֹן.", "אַזְלוֹן", "וְנַסְּרוֹן", "אַרְזָא.", "וְנַסְּרוּ", "לְאַרְזָא", "וְאִיתְחֲמֵי", "דָּמָא", "נְגַד.", "וְלֹא", "אָבָה", "יְי", "לִסְלוֹחַ.", "מִיכָּן", "שֶׁאֵין", "לוֹ", "חֵלֶק", "לְעָתִיד", "לָבוֹא.", "וְהָא", "כְתִיב", "מִלְבַד", "חַטּאוֹת", "מְנַשֶּׁה", "בֶן", "יְחִזְקִיָּהוּ", "מֶלֶךְ", "יְהוּדָה.", "נֵימַר.", "עַד", "דְּלֹא", "יַחֲזוֹר", "בֵּיהּ.", "עַל", "כָּל", "הַכְּעָסִים", "אֲשֶׁר", "הִכְעִיסוֹ", "מְנַשֶּׁה.", "נֵימַר.", "עַד", "שֶׁלֹּא", "עָשָׂה", "תְשׁוּבָה.", "וְהָא", "כְתִיב", "כִּי", "הוּא", "אָמוֹן", "הִרְבָּה", "אַשְׁמָה.", "לֹא", "הוֹסִיף", "אֶלָּא", "חִידֵּשׁ.", "וְהָכְתִיב", "וְגַם", "דָּם", "נָקִי", "שָׁפַךְ", "מְנַשֶּׁה", "הַרְבֵּה", "מְאֹד", "עַד", "אֲשֶׁר", "מִלֵּא", "אֶת", "יְרוּשָׁלַם", "פֶּה", "לָפֶה.", "וְכִי", "אֶיפְשַׁר", "לְבָשָׂר", "וְדָם", "לְמַלְאוֹת", "אֶת", "יְרוּשָׁלַם", "דָּם", "נָקִי", "פֶּה", "לָפֶה.", "אֶלָּא", "שֶׁהָרַג", "אֶת", "יְשַׁעְיָהוּ", "שֶׁהָיָה", "שָׁקוּל", "כְּמֹשֶׁה.", "דִּכְתִיב", "בֵּיהּ", "פֶּה", "אֶל", "פֶּה", "אֲדַבֶּר", "בּוֹ."]

abbrev foundInCedar (swallowed fringeShowing : Bool) := swallowed && fringeShowing
abbrev slainAndEqual : Person × Person := («isaiah», «moses»)
abbrev pursuer : Person := «menasseh-(king-of-judah)»

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 0).take 3 = ["כַּד", "דְּקָם", "מְנַשֶּׁה"]) else
  if p = «isaiah» then decide ((words.drop 3).take 4 = ["הַוָה", "פרי", "חוֹרֵי", "יְשַׁעְיָה."]) else
  if p = «moses» then decide ((words.drop 110).take 2 = ["שָׁקוּל", "כְּמֹשֶׁה."]) else
  if p = «hezekiah» then decide ((words.drop 47).take 3 = ["מְנַשֶּׁה", "בֶן", "יְחִזְקִיָּהוּ"]) else
  if p = «amon» then decide ((words.drop 71).take 3 = ["הוּא", "אָמוֹן", "הִרְבָּה"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «moses» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «amon» = true ∧
     (words.drop 15).take 5 = ["וּבְלָעֵיהּ", "אַרְזָא.", "חֲסַר", "צִיצִתָא", "דְגוּלְתֵיהּ."]) ∧
    (foundInCedar s f = true ↔ (s = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence  :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «moses» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «amon» = true ∧
     (words.drop 105).take 7 = ["אֶלָּא", "שֶׁהָרַג", "אֶת", "יְשַׁעְיָהוּ", "שֶׁהָיָה", "שָׁקוּל", "כְּמֹשֶׁה."]) ∧
    (pursuer = «menasseh-(king-of-judah)» ∧ slainAndEqual.1 = «isaiah» ∧ slainAndEqual.2 = «moses») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsaiahInTheCedar
