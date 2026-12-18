import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:20. The first flag marks a subject he is not used to, the second that he is ardent for Torah. He may study what is unfamiliar to him; so Rebbi Joḥanan may have sent two students to Rebbi Yasa. If a mourner is ardent for words of Torah, study is permitted even in a familiar subject; that may be why Bar Qappara sent students to Rebbi Joshua ben Levi’s father-in-law. -/
namespace Talmud.StudyingWithAMourner
open Catalog

def words : List String := ["וּמִלִּקְרוֹת", "בַּתּוֹרָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "וְאֵין", "דּוֹבֵר", "אֵלָיו", "דָּבָר.", "וַאֲפִילוּ", "דָבָר", "שֶׁלְתּוֹרַה.", "אָמַר", "לֵיהּ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "כָּל", "גַּרְמֵיהּ", "אִילּוּ", "תַנָּא", "לֹא", "הֲוָה", "מַיִית.", "מַאי", "כְדוֹן.", "כַּיי", "דְּאָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּשֶׁלֹּא", "הָיוּ", "יוֹדְעִין", "בְּמַה", "לִפְתּוֹחַ", "לוֹ.", "אִם", "בְּגוּפוֹ", "אִם", "בְּמָמוֹנוֹ", "אִם", "בְּנֶפֶשׁ", "בָּנָיו", "וּבְנֹתָיו.", "חַד", "תַּלְמִיד", "מִן", "דְּרַב", "חִסְדָּא", "אִיבְאַשׁ.", "שְׁלַח", "לֵיהּ", "תְּרֵין", "תַּלְמִידִין", "דְּיִתְנוּן", "עִימֵּיהּ.", "אִיתְעֲבִיד", "קוֹמֵיהוֹן", "כְּמִין", "חִיוִי", "וְאַפְסְקוּן", "וּדְמָךְ.", "חַד", "תַּלְמִיד", "מִן", "דְּבַר", "פְּדָיָה", "אִיבְאַשׁ.", "שְׁלַח", "לֵיהּ", "תְּרֵין", "תַּלְמִידִין", "דְּיִתְנוּן", "עִימֵּיהּ.", "אִיתְעֲבִיד", "קוֹמֵיהוֹן", "כְּמִין", "(כּוֹסְבָא)", "[כּוֹכְבָא]", "וְאַפְסְקוּן", "וּדְמָךְ.", "תַּנֵּי.", "אֲבָל", "שׁוֹנֶה", "הוּא", "בְמָקוֹם", "שֶׁאֵינוֹ", "רָגִיל.", "כְּהָדָא", "רִבִּי", "יָסָא", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שְׁלַח", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "תְּרֵין", "תַּלְמִידִין", "דְּיִתְנוּן", "עִימֵּיהּ.", "אִין", "מִשּׁוּם", "דְּשָׁרִי", "לָא", "יָדְעִין.", "וְאִין", "מִשֵּׁם", "דְּלָא", "רָגִיל", "לָא", "יָדְעִין.", "וְרִבִּי", "יָסָא", "לֹא", "רָגִיל.", "אֶלָּא", "כְגוֹן", "אִילֵּין", "מִילֵּיהוֹן", "דְּרַבָּנִן", "דְּבַר", "נַשׁ", "מִישְׁתָּאִיל", "בְּהוֹן", "וְקַיַים", "לֵיהּ", "כְּמָאן", "דְלָא", "רָגִיל.", "רִבִּי", "יוֹסֵי", "בַּר", "פֵּיטְרֻס", "חָמוֹי", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "קַדְמַיָיא", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "שְׁלַח", "לֵיהּ", "בַּר", "קַפָּרָא", "תְּרֵין", "תַּלְמִידִין", "דְּיִתְנוּן", "עִימֵּיהּ.", "אִין", "דְּשָׁרִי", "לָא", "יָדְעִין.", "וְאִין", "מִשֵּׁם", "שְׁהָיָה", "לָהוּט", "אַחַר", "הַתּוֹרָה", "לָא", "יָדְעִין.", "וְתַנֵּי", "כֵן.", "אִם", "הָיָה", "לָהוּט", "אַחַר", "הַתּוֹרָה", "מוּתָּר."]

abbrev mayStudy (unfamiliar ardent : Bool) : Bool := unfamiliar || ardent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 102).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 29).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rav-chisda» then decide ((words.drop 53).take 2 = ["דְּרַב", "חִסְדָּא"]) else
  if p = «bar-pedaiah» then decide ((words.drop 71).take 2 = ["דְּבַר", "פְּדָיָה"]) else
  if p = «rabbi-assi» then decide ((words.drop 95).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rebbi-yose-b-petrus» then decide ((words.drop 137).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "פֵּיטְרֻס"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 142).take 4 = ["דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «bar-kappara» then decide ((words.drop 152).take 2 = ["בַּר", "קַפָּרָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 5).take 4 = ["וְאֵין", "דּוֹבֵר", "אֵלָיו", "דָּבָר."]) else
  false

theorem textualCase (a : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «bar-pedaiah» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-yose-b-petrus» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 88).take 6 = ["אֲבָל", "שׁוֹנֶה", "הוּא", "בְמָקוֹם", "שֶׁאֵינוֹ", "רָגִיל."]) ∧
    (mayStudy true a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «bar-pedaiah» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-yose-b-petrus» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 172).take 6 = ["אִם", "הָיָה", "לָהוּט", "אַחַר", "הַתּוֹרָה", "מוּתָּר."]) ∧
    (mayStudy u true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.StudyingWithAMourner
