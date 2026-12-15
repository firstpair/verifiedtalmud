import VerifiedTalmud.Catalog
/-! 1:1:21. The flags mark a star that rises sometimes early and sometimes late, and the morning hind, which comes at a fixed time. Rebbi Yose bar Abun says one who identifies them errs. Israel’s deliverance grows little by little like the dawn: Mordecai sits at the gate, Haman takes the garment and horse, Mordecai returns to the gate, Mordecai leaves in royal garb, and then the Jews have light. Rebbi Ḥiyya the Great is the catalog’s Rabbi Chiyya. -/
namespace Talmud.TheMorningHindOfArbela
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בוּן", "הֲדָא", "אַיַילְתָּא", "דְשַׁחֲרָא", "מַאן", "דְּאָמַר", "כּוֹכָבְתָא", "הִיא", "טָעְיָא", "זִימְנִין", "דְּהִיא", "מְקַדְּמָא", "וְזִימְנִין", "דְּהִיא", "מְאַחֲרָה.", "מַאי", "כְּדוֹן", "כְּמִין", "תְּרֵין", "דֻּקוֹרְנִין", "דִּנְהוֹר", "דְסַלְּקִין", "מִן", "מַדִּינְחָא", "וּמְנָהֲרִין.", "דֵּלֹמָא", "רִבִּי", "חִיָיא", "רַבָּא", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא", "הַוּוּ", "מְהַלְּכִין", "בַּהֲדָא", "בִקְעַת", "אַרְבֶּל", "בִּקְרִיצְתָּה", "וְרָאוּ", "אַיֶילֶת", "הַשַׁחַר", "שֶׁבָּקַע", "אוֹרָהּ.", "אָמַר", "רִבִּי", "חִיָיא", "רַבָּה", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא", "בִּירְבִּי", "כַּךְ", "הִיא", "גְאוּלָּתָן", "שֶׁל", "יִשְׂרָאֵל", "בִּתְּחִילָּה", "קִימְאָה", "קִימְאָה", "כָּל", "מָה", "שֶׁהִיא", "הוֹלֶכֶת", "הִיא", "רָבָה", "וְהוֹלֶכֶת.", "מַאי", "טַעְמָא", "כִּי", "אֵשֵׁב", "בַּחוֹשֶׁךְ", "יי", "אוֹר", "לִי.", "כָּךְ", "בַּתְּחִילָּה", "וּמָרְדְּכַי", "יוֹשֵׁב", "בְּשַׁעַר", "הַמֶּלֶךְ.", "וְאַחַר", "כַּךְ", "וַיִּקַּח", "הָמָן", "אֶת", "הַלְּבוּשׁ", "וְאֶת", "הַסּוּס.", "וְאַחַר", "כַּךְ", "וַיָּשָׁב", "מָרְדְּכַי", "אֶל", "שַׁעַר", "הַמֶּלֶךְ.", "וְאַחַר", "כַּךְ", "וּמָרְדְּכַי", "יָצָא", "מִלִּפְנֵי", "הַמֶּלֶךְ", "בִּלְבוּשׁ", "מַלְכוּת.", "וְאַחַר", "כַּךְ", "לַיְּהוּדִים", "הָיִתָה", "אוֹרָה", "וְשִׂמְחָה."]

abbrev couldBeVenus (starVaries hindFixed : Bool) : Bool := !(starVaries && hindFixed)
abbrev saidTo (a b : Person) : Bool := decide (a = «rabbi-chiyya») && decide (b = «shimon-b-chalafta»)
abbrev stages : List Person := [«mordekhai», «haman», «mordekhai», «mordekhai»]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 4 = ["יוֹסֵי", "בֵּי", "רִבִּי", "בוּן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 32).take 2 = ["חִיָיא", "רַבָּא"]) else
  if p = «shimon-b-chalafta» then decide ((words.drop 35).take 3 = ["שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא"]) else
  if p = «mordekhai» then decide ((words.drop 83).take 1 = ["וּמָרְדְּכַי"]) else
  if p = «haman» then decide ((words.drop 90).take 1 = ["הָמָן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 9).take 10 = ["מַאן", "דְּאָמַר", "כּוֹכָבְתָא", "הִיא", "טָעְיָא", "זִימְנִין", "דְּהִיא", "מְקַדְּמָא", "וְזִימְנִין", "דְּהִיא"]) ∧
    (couldBeVenus true true = false ∧ couldBeVenus false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 49).take 8 = ["אָמַר", "רִבִּי", "חִיָיא", "רַבָּה", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא"]) ∧
    (saidTo «rabbi-chiyya» «shimon-b-chalafta» = true ∧ saidTo «shimon-b-chalafta» «rabbi-chiyya» = false ∧ stages.length = 4 ∧ stages.head? = some «mordekhai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMorningHindOfArbela
