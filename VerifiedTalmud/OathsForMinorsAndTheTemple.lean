import VerifiedTalmud.Catalog
/-! 6:5:1. The flags give the claimant’s status. Rabbi Abba bar Mamal and Rabbi Ila discuss the minor and the heir at 6:5:2. An oath is taken for a minor although not on his own claim. -/
namespace Talmud.OathsForMinorsAndTheTemple
open Catalog

def words : List String := ["משנה:", "אֵין", "נִשְׁבָּעִין", "עַל", "טַעֲנַת", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "וְאֵין", "מַשְׁבִּיעִין", "אֶת", "הַקָּטָן", "אֲבָל", "נִשְׁבָּעִים", "לַקָּטָן", "וְלַהֶקְדֵּשׁ:"]

def context6s5p2 : List String := ["הלכה:", "אֵין", "נִשְׁבָּעִין", "עַל", "טַעֲנַת", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "כול׳.", "כְּתִיב", "כִּי", "יִתֵּן", "אִישׁ", "אֶל", "רֵעֵהוּ.", "פְּרָט", "לְקָטָן.", "עַד", "כְּדוֹן", "בְּשֶׁנָּתַן", "לוֹ", "קָטָן", "וּתְבָעוֹ", "קָטָן.", "נָתַן", "לוֹ", "קָטָן", "וּתְבָעוֹ", "גָּדוֹל.", "תַּלְמוּד", "לוֹמַר", "רֵעֵהוּ.", "עַד", "שֶׁיְּהֵא", "נְתִינָתוֹ", "וּתְבִיעָתוֹ", "שָׁוִין.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "לֵית", "הָדָא", "פְשִׁיטָא", "עַל", "דְּרִבִּי", "יוֹחָנָן", "דְּאָמַר.", "הַטּוֹעֵן", "לַחֲבֵירוֹ", "טַעֲנַת", "גַּנָּב", "בָּאֲבֵידָה", "חַיָיב.", "אֵיכָן", "אֲבֵידָתִי.", "אָמַר", "לוֹ.", "נִגְנְבָה.", "אָמַר", "רִבִּי", "בָּא.", "תִּיפְתָּר", "שֶׁאָמַר", "לוֹ.", "עַד", "שֶׁאַתְּ", "קָטָן", "תְּבַעְתָּנִי", "וְנִפְטַרְתִּי", "מִשְּׁבוּעָתָךְ.", "שְׁבוּעַת", "יְי", "תִּהְיֶה", "בֵּין", "שְׁנֵיהֶם.", "לְהוֹצִיא", "הַיּוֹרֵשׁ.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "בְּיוֹרְשָׁיו", "הִיא", "מַתְנִיתָה."]
abbrev swears2203 (deaf insane minor : Bool) := !(deaf || insane || minor)
abbrev swearsFor2203 (_minor : Bool) : Bool := true
def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context6s5p2.drop 38).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context6s5p2.drop 46).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context6s5p2.drop 79).take 2 = ["רִבִּי", "אִילָא"]) else
  if p = «rabbi-assi» then decide ((context6s5p2.drop 82).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase (d i m : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 1).take 7 = ["אֵין", "נִשְׁבָּעִין", "עַל", "טַעֲנַת", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן"]) ∧
    (swears2203 d i m = true ↔ d = false ∧ i = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> cases m <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 12).take 4 = ["אֲבָל", "נִשְׁבָּעִים", "לַקָּטָן", "וְלַהֶקְדֵּשׁ:"]) ∧
    (swearsFor2203 true = true ∧ swears2203 false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathsForMinorsAndTheTemple
