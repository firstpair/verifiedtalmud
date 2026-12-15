import VerifiedTalmud.Catalog
/-! 1:5:1–2. The first flag marks a virgin, the second the priests’ court. A virgin collected 400 zuz there; a widow, of Israel or of priests, has a maneh, 100 zuz. The first flag marks Judea, the second the tradition that Judah killed Esau. The persecution was aimed at Judea because of that tradition. -/
namespace Talmud.JudeanPersecutionAndPriestlyKetubba
open Catalog

def paragraph1 : List String := ["משנה:", "הָאוֹכֵל", "אֵצֶל", "חָמִיו", "בִּיהוּדָה", "שֶׁלֹּא", "בְעֵדִים", "אֵינוֹ", "יָכוֹל", "לִטְעוֹן", "טַעֲנַת", "בְּתוּלִים", "מִפְּנֵי", "שֶׁמִּתְיָחֵד", "עִמָּהּ.", "אֶחָד", "אַלְמָנַת", "יִשְׂרָאֵל", "וְאֶחָד", "אַלְמָנַת", "כֹּהֲנִים", "כְּתוּבָּתָן", "מְנָה.", "בֵּית", "דִּין", "שֶׁלַּכֹּהֲנִים", "הָיוּ", "גוֹבִין", "לַבְּתוּלָה", "אַרְבַּע", "מֵאוֹת", "זוּז", "וְלֹא", "מִיחוּ", "בְיָדָם", "חֲכָמִים."]
def paragraph2 : List String := ["הלכה:", "הָאוֹכֵל", "אֵצֶל", "חָמִיו", "כול׳.", "בָּרִאשׁוֹנָה", "גָזְרוּ", "שְׁמָד", "בִּיהוּדָה.", "שֶׁכֵּן", "מְסוֹרֶת", "לָהֶם", "מֵאֲבוֹתָם", "שֶׁיְּהוּדָה", "הָרַג", "אֶת", "עֵשָׂו.", "דִּכְתִיב", "יָדְךָ", "בְּעוֹרֶף", "אוֹיְבֶיךָ.", "וְהָיוּ", "הוֹלְכִין", "וּמְשַׁעְבְּדִין", "בָּהֶן", "וְאוֹנְסִין", "אֶת", "בְּנוֹתֵיהֶן", "וְגָזְרוּ", "שֶׁיְּהֵא", "אִיסְטְרָטֵיוֹס", "בּוֹעֵל", "תְּחִילָּה.", "הִתְקִינוּ", "שֶׁיְּהֵא", "בַּעֲלָהּ", "בָּא", "עָלֶיהָ", "עוֹדָהּ", "בְּבֵית", "אָבִיהָ.", "שֶׁמִּתּוֹךְ", "שֶׁהִיא", "יוֹדַעַת", "שֶׁאֵימַת", "בַּעֲלָהּ", "עָלֶיהָ", "עוֹד", "הִיא", "נִגְרֶרֶת.", "מִּכָּל", "מָקוֹם", "אֵין", "סוֹפָהּ", "לְהִיבָּעֵל", "מֵאִיסְטְרָטֵיוֹס.", "אֲנוּסָה", "הִיא", "וַאֲנוּסָה", "מוּתֶּרֶת", "לְבֵיתָהּ.", "כֹּהֲנוֹת", "מָה", "הָיוּ", "עוֹשׂוֹת.", "מַטְמִינוֹת", "הָיוּ.", "וְיַטְמִינוּ", "אַף", "בְּנוֹת", "יִשְׂרָאֵל.", "קוֹל", "יוֹצֵא", "וּמַלְכוּתָא", "שָׁמְעָה", "וְאִילֵּין", "וְאִילֵּין", "מִתְעָרְבְבִין.", "מַה", "סֵימָן", "הָיָה", "לָהֶן.", "קוֹל", "מַגֵּרוֹס", "בָּעִיר.", "מִשְׁתֶּה", "שָׁם", "מִשְׁתֶּה", "שָׁם.", "אוֹר", "הַנֵּר", "בִּבְרוֹר", "חַיִל.", "שָׁבוּעַ", "בֶּן", "שָׁבוּעַ", "בֶּן.", "אַף", "עַל", "פִּי", "שֶׁבָּטַל", "הַשְּׁמָד", "הַמִנְהַג", "לא", "בָטַל.", "כַּלָּתוֹ", "שֶׁלְּרִבִּי", "הוֹשַׁעְיָה", "נִכְנְסָה", "מְעוּבֶּרֶת."]

def words : List String := paragraph1 ++ paragraph2
abbrev ketubbaZuz (virgin priestCourt : Bool) : Nat := if virgin && priestCourt then 400 else if virgin then 200 else 100
abbrev persecuted (inJudea traditionOfKilling : Bool) : Bool := inJudea && traditionOfKilling

def inPassage (p : Person) : Bool :=
  if p = «judah» then decide ((words.drop 49).take 2 = ["שֶׁיְּהוּדָה", "הָרַג"]) else
  if p = «esau» then decide ((words.drop 51).take 2 = ["אֶת", "עֵשָׂו."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «judah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 23).take 9 = ["בֵּית", "דִּין", "שֶׁלַּכֹּהֲנִים", "הָיוּ", "גוֹבִין", "לַבְּתוּלָה", "אַרְבַּע", "מֵאוֹת", "זוּז"]) ∧
    (ketubbaZuz true true = 400 ∧ ketubbaZuz false p = 100) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «judah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 45).take 8 = ["שֶׁכֵּן", "מְסוֹרֶת", "לָהֶם", "מֵאֲבוֹתָם", "שֶׁיְּהוּדָה", "הָרַג", "אֶת", "עֵשָׂו."]) ∧
    (persecuted true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JudeanPersecutionAndPriestlyKetubba
