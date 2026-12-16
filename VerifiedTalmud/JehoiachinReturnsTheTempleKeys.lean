import VerifiedTalmud.Catalog
/-! 6:2:7. The requesting king is Nebuchadnezzar. Jehoiachin is the king of Judah to whom the request is relayed. Both anonymous accounts concern the king sought by Nebuchadnezzar. Only one describes something like a hand. -/
namespace Talmud.JehoiachinReturnsTheTempleKeys
open Catalog

def words : List String := ["אַתְּ", "מוֹצֵא.", "בְּשָׁעָה", "שֶׁעָלָה", "נְבוּכַדְנֶצַּר", "לְכָאן", "בָּא", "וְיָשַׁב", "לוֹ", "בְדִיפְנֵי", "שֶׁלְאַנְטִוֹכִיָּה", "וְיָצָאָה", "סַנְהֶדְרִין", "גְּדוֹלָה", "לִקְרָאתוֹ", "וְאָמְרָה", "לוֹ.", "הִגִּיעַ", "זְמַן", "הַבַּיִת", "הַזֶּה", "לִיחָרֵב.", "אָמַר", "לָהֶן.", "אוֹתוֹ", "שֶׁהִמְלַכְתִּי", "אוֹתוֹ", "עֲלֵיכֶם", "תְּנוּהוּ", "לִי", "וַאֲנִי", "הוֹלֵךְ", "לִי.", "בָּאוּ", "וְאָמְרוּ", "לִיהוֹיָכִין", "מֶלֶךְ", "יְהוּדָה.", "נְבוּכַדְנֶצַּר", "בָּעֵי", "לָךְ.", "כֵּיוָן", "שֶׁשָּׁמַע", "מֵהֶן", "כָּךְ", "נָטַל", "מַפְתֵּיחוֹת", "שֶׁלְבֵית", "הַמִּקְדָּשׁ.", "עָלָה", "לְגַגּוֹ", "שֶׁלְהֵיכָל.", "אָמַר", "לָפָנָיו.", "רִבּוֹנוֹ", "שֶׁלְעוֹלָם.", "לִכְשֶׁעָבַר", "הָיִינוּ", "נֶאֱמָנִין", "לָךְ", "וְהָיוּ", "מַפְתֵּיחוֹתֵיךָ", "מְסוּרִין", "לָנוּ.", "עַכְשָׁיו", "שֶׁאֵין", "אָנוּ", "נֶאֱמָנִין", "הֲרֵי", "מַפְתֵּחוֹתֵיךָ", "מְסוּרִין", "לָךְ.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "זְרָקָן", "וְעוֹד", "לֹא", "יָרְדוּ.", "וְחוֹרָנָה", "אָמַר.", "רָאָה", "כְמִין", "יָד", "נוֹטַלְּתַן", "מִיָּדוֹ.", "כֵּיוָן", "שֶׁרָאוּ", "כָּל", "חוֹרֵי", "יְהוּדָה", "כֵן", "עָלוּ", "לְרֹאשׁ", "גַּגּוֹתֵיהֶן", "וְנָפְלוּ", "וָמֵתוּ.", "הָדָא", "הוּא", "דִכְתִיב", "מַשָּׂא", "גֵּיא", "חִיזָּיוֹן", "מַה", "לָּךְ", "אֵיפוֹא", "כִּי", "עָלִית", "כּוּלָּךְ", "לַגַּגּוֹת.", "תְּשׁוּאוֹת", "מְלֵאָה", "עִיר", "הוֹמִיָּה", "וגו׳."]

abbrev demand1195 := («nebuchadnezzar»,«jehoiachin»)
abbrev keys1195 (hand : Bool) := («jehoiachin», if hand then "taken by a hand" else "thrown and never returned")

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 4).take 1 = ["נְבוּכַדְנֶצַּר"]) else
  if p = «jehoiachin» then decide ((words.drop 35).take 1 = ["לִיהוֹיָכִין"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 33).take 8 = ["בָּאוּ", "וְאָמְרוּ", "לִיהוֹיָכִין", "מֶלֶךְ", "יְהוּדָה.", "נְבוּכַדְנֶצַּר", "בָּעֵי", "לָךְ."]) ∧
    (demand1195.1 = «nebuchadnezzar» ∧ demand1195.2 = «jehoiachin» ∧ demand1195.1 ≠ demand1195.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 68).take 19 = ["הֲרֵי", "מַפְתֵּחוֹתֵיךָ", "מְסוּרִין", "לָךְ.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "זְרָקָן", "וְעוֹד", "לֹא", "יָרְדוּ.", "וְחוֹרָנָה", "אָמַר.", "רָאָה", "כְמִין", "יָד", "נוֹטַלְּתַן", "מִיָּדוֹ."]) ∧
    ((keys1195 h).1 = demand1195.2 ∧ (keys1195 h).2 ≠ (keys1195 (!h)).2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.JehoiachinReturnsTheTempleKeys
