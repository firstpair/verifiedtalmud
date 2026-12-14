import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10:2:16. The flags mark parting from Peor and loss of life. Rabbi Elazar: as a nail does not leave a door without wood, so one does not leave Peor without lives. The passage then tells of Sabbatai of Ulam and Menaḥem of Guvta-Ariaḥ. Plain רבי לעזר in the Jerusalem Talmud is taken to be Rabbi Elazar ben Pedat. He asked for one bull, one ram and one sheep, three in all; he was told that Peor needs no offering, only that he expose himself. -/
namespace Talmud.PeorCostsLives
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "מָה", "הַמַּסְמֵר", "הַזֶּה", "אֵי", "אֶיפְשַׁר", "לוֹ", "לִפְרוֹשׁ", "מִן", "הַדֶּלֶת", "בְּלֹא", "עֵץ", "כָּךְ", "אֵי", "אֶיפְשַׁר", "לִפְרוֹשׁ", "מִן", "הַפְּעוֹר", "בְּלֹא", "נְפָשׁוֹת.", "מַעֲשֶׂה", "בְּסוֹבְתָה", "מֵאוּלָם", "שֶׁהִשְׂכִּיר", "חֲמוֹרוֹ", "לְגוֹיָה", "אַחַת", "לְהִשְׁתַּחֲווֹת", "לִפְעוֹר.", "כֵּיוָן", "שֶׁהִגִּיעוּ", "לְבֵיתוֹ", "שֶׁלִּפְעוֹר", "אָמְרָה", "לוֹ.", "הַמְתֵּן", "לִי", "כָאן", "עַד", "שֶׁאִיכָּנֵס", "וְאֶשְׁתַּחֲוֶה", "לִפְעוֹר.", "כֵּיוָן", "שֶׁיָּצָאת", "אָמַר", "לָהּ.", "הַמְתִּינִי", "לִי", "כָּאן", "עַד", "שֶׁאִיכָּנֵס", "וְאֶעֱשֶׂה", "כְמוֹת", "שֶׁעָשִׂית.", "מֶה", "עָשָׂה.", "נִכְנַס", "וְעָשָׂה", "אֶת", "צְרָכָיו", "וְקִינַּח", "עַצְמוֹ", "בְחוֹטְמוֹ", "שֶׁלִּפְעוֹר.", "וְהָיוּ", "הַכֹּל", "מְקַלְּסִין", "לְפָנָיו", "וְאוֹמְרִין.", "לֹא", "עָשָׂה", "אָדָם", "כְּשֵׁם", "שֶׁעָשָׂה", "זֶה.", "מַעֲשֶׂה", "בִּמְנַחֵם", "אִישׁ", "גּוּפְתָּה", "אָרִיחַ", "שֶׁהָיָה", "מְגַלְגֵּל", "בָּחָבִיּוֹת", "וּבָא", "אֵלָיו", "שָׂרוֹ", "שֶׁלִּפְעוֹר", "בָּלַּיְלָה.", "מָה", "עָשָׂה.", "נָטַל", "אֶת", "הַשְּׁפוּד", "וְעָמַד", "עָלָיו", "וּבָרַח", "מִמֶּנּוּ.", "בָּא", "אֵלָיו", "בַּלַּיְלָה", "הַשֵּׁינֵי", "אָמַר", "לוֹ.", "מְנַחֵם.", "מַה", "אַתָּה", "מְקַלְלֵינִי.", "נִתְיָירֵא", "מִמֶּנּוּ", "וְאָמַר", "לוֹ.", "עוֹד", "אֵינִי", "מְקַלְלָךְ.", "מַעֲשֶׂה", "בְשִׁלְטוֹן", "אֶחָד", "שֶׁבָּא", "מִמְּדִינַת", "הַיָּם", "לְהִשְׁתַּחֲוֹת", "לִפְעוֹר.", "אָמַר", "לָהֶן.", "הֱבִיאוּ", "לִי", "פָּר", "אֶחָד", "אַיִל", "אֶחָד", "כֶּבֶשׂ", "אֶחָד", "לְהִשְׁתַּחֲוֹת", "לִפְעוֹר.", "אָמְרוּ", "לוֹ.", "אֵין", "אַתָּה", "זָקוּק", "לְכָל", "אֵילּוּ.", "אֵין", "אַתְּ", "אֶלָּא", "כִמְגַלֶּה", "עַצְמָךְ", "לוֹ.", "מָה", "עָשָׂה.", "גִּירָה", "בָהֶם", "סניגורים", "וְהָיוּ", "מַכִּין", "אוֹתָן", "וּמְפַצְּעִין", "אֶת", "מוֹחֵיהֶם", "בְּגִיזִירִין", "וְאוֹמְרִים", "לָהֶן.", "אִי", "לָכֶם", "וּלְטָעוּתְכֶם."]

abbrev parting (fromPeor livesLost : Bool) := !fromPeor || livesLost
abbrev offering (bull ram sheep : Nat) : Nat := bull + ram + sheep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  if p = «sabbatai-of-ulam» then decide ((words.drop 23).take 2 = ["בְּסוֹבְתָה", "מֵאוּלָם"]) else
  if p = «menahem-of-guvta-ariah» then decide ((words.drop 78).take 4 = ["בִּמְנַחֵם", "אִישׁ", "גּוּפְתָּה", "אָרִיחַ"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «sabbatai-of-ulam» = true ∧
     inPassage «menahem-of-guvta-ariah» = true ∧
     (words.drop 3).take 7 = ["מָה", "הַמַּסְמֵר", "הַזֶּה", "אֵי", "אֶיפְשַׁר", "לוֹ", "לִפְרוֹשׁ"]) ∧
    (parting true false = false ∧ parting true true = true ∧ parting false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b r : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «sabbatai-of-ulam» = true ∧
     inPassage «menahem-of-guvta-ariah» = true ∧
     (words.drop 126).take 8 = ["הֱבִיאוּ", "לִי", "פָּר", "אֶחָד", "אַיִל", "אֶחָד", "כֶּבֶשׂ", "אֶחָד"]) ∧
    (offering 1 1 1 = 3 ∧ offering b r 0 = b + r) := by
  refine ⟨by decide, ?_⟩
  unfold offering
  omega

end Talmud.PeorCostsLives
