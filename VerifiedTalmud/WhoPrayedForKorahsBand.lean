import VerifiedTalmud.Catalog
/-! 10:1:19. Rebbi Samuel bar Naḥman says Moses, reading “Reuben shall live”; Rebbi Joshua ben Levi says Hannah, reading “He sends down into the pit and lifts.” Rebbi Yose ben Ḥanina: the first flag says the item was theirs, the second that it was on loan in an Israelite’s hand; even such a needle was swallowed. -/
namespace Talmud.WhoPrayedForKorahsBand
open Catalog

def words : List String := ["וַיֵּרְדוּ", "הֵם", "וְכָל", "אֲשֶׁר", "לָהֶם", "חַיִּים", "שְׁאוֹלָה.", "רִבִּי", "בֶּרֶכְיָה", "בְשֵׁם", "רִבִּי", "חֶלְבּוֹ.", "אַף", "שְׁמוֹתֵיהֶם", "פָּרְחוּ", "מִתּוֹךְ", "טֹמְסוֹתֵיהֶם.", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "אֲפִילוּ", "מַחַט", "שֶׁהָיְתָה", "שְׁאוּלָה", "בְיַד", "יִשְׂרָאֵל", "מִיָּדָם", "אַף", "הִיא", "נִבְלְעָה", "עִמָּהֶן.", "דִּכְתִיב", "וַיֵּרְדוּ", "הֵם", "וְכָל", "אֲשֶׁר", "לָהֶם", "חַיִּים", "שְׁאוֹלָה.", "וּמִי", "נִתְפַּלֵּל", "עֲלֵיהֶם.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "אָמַר.", "מֹשֶׁה", "נִתְפַּלֵּל", "עֲלֵיהֶם.", "יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "חַנָּה", "נִתְפַּלְלְה", "עֲלֵיהֶן.", "הִיא", "דַּעְתֵּיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "דְּאָמַר", "רִבִּי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "רִבִּי", "יוֹסֵי.", "כָּךְ", "הָיְתָה", "(דַּעְתּוֹ)", "[עֲדָתוֹ]", "שֶׁלְּקֹרַח", "שׁוֹקַעַת", "וְיוֹרֶדֶת", "עַד", "שֶׁעָמְדָה", "חַנָּה", "וְנִתְפַּלְלָה", "עֲלֵיהֶם", "וְאָמְרָה.", "יְי", "מֵמִית", "וּמְחַיֶּה", "מוֹרִיד", "שְׁאוֹל", "וַיָּעַל."]

abbrev prayedForThem (p : Person) : Person := if p = «rabbi-shmuel-b-nahmani» then «moses» else «hannah»
abbrev swallowed (theirs lentToIsrael : Bool) : Bool := theirs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 18).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 44).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 56).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «moses» then decide ((words.drop 49).take 1 = ["מֹשֶׁה"]) else
  if p = «hannah» then decide ((words.drop 61).take 1 = ["חַנָּה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 44).take 19 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "אָמַר.", "מֹשֶׁה", "נִתְפַּלֵּל", "עֲלֵיהֶם.", "יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "חַנָּה", "נִתְפַּלְלְה"]) ∧
    (prayedForThem «rabbi-shmuel-b-nahmani» = «moses» ∧ prayedForThem «rabbi-yehoshua-b-levi» = «hannah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 22).take 10 = ["אֲפִילוּ", "מַחַט", "שֶׁהָיְתָה", "שְׁאוּלָה", "בְיַד", "יִשְׂרָאֵל", "מִיָּדָם", "אַף", "הִיא", "נִבְלְעָה"]) ∧
    (swallowed a b = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhoPrayedForKorahsBand
