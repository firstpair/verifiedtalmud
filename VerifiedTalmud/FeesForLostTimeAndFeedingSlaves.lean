import VerifiedTalmud.Catalog
/-! 4:3:3–4. The flags mark teaching laws and rules, which must be free, and payment for lost time. Bible and translation may be paid for; for laws they take only compensation for lost time. The speaker, Rebbi Yudan son of Rebbi Ismael, has no catalog entry. The flags mark the two reasons the Sages offered: that her body is his, and that her soul and body belong to Heaven. Either reason yields that he may feed the slave, and a baraita was found that says so. Rebbi Ze‘ura raised the question. -/
namespace Talmud.FeesForLostTimeAndFeedingSlaves
open Catalog

def paragraph3 : List String := ["כְּתִיב", "רְאֵה", "לִימַּדְתִּי", "אֶתְכֶם", "חוּקִּים", "וּמִשְׁפָּטִים.", "מָה", "אֲנִי", "בְחִינָּם", "אַף", "אַתֶּם", "בְּחִינָּם.", "יָכוֹל", "מִקְרָא", "וְתַרְגּוּם", "כֵּן.", "תַּלְמוּד", "לוֹמַר", "חֻקִּים", "וּמִשְׁפָּטִים.", "חֻקִּים", "וּמִשְׁפָּטִים", "אַתֶּם", "מְלַמְּדִים", "בְּחִנָּם.", "וְאֵי", "אַתֶּם", "מְלַמְּדִין", "בְּחִנָּם", "מִקְרָא", "וְתַרְגּוּם.", "וְכֵן", "חָמֵיי", "מַתְנִיָיתָא", "נָסְבִין", "אַגְרִיהוֹן.", "אָמַר", "רִבּי", "יוּדָן", "בֵּירִבִּי", "יִשְׁמָעַאל.", "שְׂכָר", "בְּטֵילָן", "הֵן", "נוֹטְלִין."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "זְעוּרָא.", "מִדִּבְרֵיהֶן", "זָן", "אֶת", "עֲבָדָיו", "וְאֵינוֹ", "זָן", "אֶת", "עַבְדּוֹ.", "הֲווֹן", "בָּעֶיי", "מֵימַר.", "מָאן", "דָּמַר.", "הַטְּהוֹרָה", "נַפְשָׁהּ", "לַשָּׁמַיִם", "וְגוּפָהּ", "שֶׁלּוֹ.", "וְזוֹ", "הוֹאִיל", "וְגוֹפָהּ", "וְנַפְשָׁהּ", "לַשָּׁמַיִם", "זָן", "אֶת", "עַבְדּוֹ.", "מָאן", "דָּמַר.", "שֶׁאִם", "יִרְצֶה", "הֲרֵי", "מוֹכְרָהּ", "לַגּוֹיִם", "אוֹ", "מַאֲכִילָהּ", "לַכְּלָבִים.", "וזוֹ", "הוֹאִיל", "וְגוּפָהּ", "שֶׁלּוֹ", "וְאֵינוֹ", "מוֹכְרָהּ", "לַגּוֹיִם", "וְאֵינוֹ", "מַאֲכִילָהּ", "לַכְּלָבִים", "זָן", "אֶת", "עַבְדּוֹ.", "אַשְׁכָּח", "תַּנֵּי.", "זָן", "אֶת", "עַבְדּוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev mayTakeFee (lawsAndRules forLostTime : Bool) := !lawsAndRules || forLostTime
abbrev mayFeed (bodyHis soulHeavens : Bool) := bodyHis || soulHeavens

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 46).take 2 = ["רִבִּי", "זְעוּרָא."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 41).take 4 = ["שְׂכָר", "בְּטֵילָן", "הֵן", "נוֹטְלִין."]) ∧
    (mayTakeFee true false = false ∧ mayTakeFee false l = true ∧ mayTakeFee true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 53).take 3 = ["זָן", "אֶת", "עַבְדּוֹ."]) ∧
    (mayFeed true s = true ∧ mayFeed b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.FeesForLostTimeAndFeedingSlaves
